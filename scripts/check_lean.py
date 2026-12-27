#!/usr/bin/env python3
"""Check one Lean module with a compiler lock and resource limits.

usage: python3 -B scripts/check_lean.py <source> --log-dir <dir> [--lane 1..16]
           [--project-dir formal] [--package cfsg --package TauCeti]
           [--seconds 3600] [--memory-mb N] [--rss-limit-mb N]

The module's imports must already be built; this command never runs a Lake build. It
compiles one source with `lake env lean`, one Lean thread and a wall timeout. Memory is
limited twice, by Lean's allocator limit (-M) and by a watchdog that samples the RSS of
the whole process group every 0.1 s; both default to, and may not exceed, MAX_MB
(36 GiB). The new object replaces the old one only after the check succeeds. The log and
a receipt (hashes of the source and of its direct imports, limits, result) go to
--log-dir, which must be outside the repository and the project. Run it from any
directory; <source> is relative to the project (default: formal/).

- Lanes: `--lane 1` takes formal/.lake/one-lean-compiler.lock and `--lane k`, for
  2 <= k <= MAX_LANES = 16, formal/.lake/lane<k>-compiler.lock, so at most one check
  compiles in each lane.
- Dependencies: a source may also be a module of a compiled package
  `.lake/packages/<name>` named with `--package <name>` (AxiomMath's `cfsg` and
  `TauCeti`). Its module name is taken relative to that package (`lean -R`), its object
  goes to that package's `.lake/build/lib/lean`, and the `leanOptions` of the package's
  lakefile.toml (package level, then the library containing the module) are passed with
  -D, as `lake build` passes them. It compiles with the package root as working
  directory, as in the package's own build, because some AxiomMath modules read data
  files by paths relative to the working directory; `lake -d <project> env` keeps the
  project's workspace. Project modules compile in the project root.
- A direct import is checked (object present, receipt consistent) when its source is in
  the project or in a `--package`. Other imports (Mathlib and its dependencies, from
  Mathlib's cache, and Lean itself) are taken as built.
- While scripts/build_lean.py runs, it holds formal/.lake/build-lean.lock and publishes a
  token; a check then runs only with that token (BUILD_LEAN_TOKEN). Without a running
  build, a check takes that lock itself, so separate checks never overlap a build.
- Wall time: at most 3600 s, except for AxiomMath's slow O'N data files (LONG_MODULES),
  which may take up to LONG_SECONDS = 10800 s.
"""
from pathlib import Path
import argparse
import contextlib
import fcntl
import hashlib
import json
import os
import re
import selectors
import signal
import subprocess
import sys
import tempfile
import time
import tomllib

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"
MAX_LANES = 16
LANE_LOCK_NAMES = {1: ".lake/one-lean-compiler.lock",
                   **{k: f".lake/lane{k}-compiler.lock" for k in range(2, MAX_LANES + 1)}}
SCHED_LOCK_NAME, SCHED_TOKEN_NAME = ".lake/build-lean.lock", ".lake/build-lean.token"
LANE_LOCKS = {k: FORMAL / v for k, v in LANE_LOCK_NAMES.items()}
SCHED_LOCK = FORMAL / SCHED_LOCK_NAME
SCHED_TOKEN = FORMAL / SCHED_TOKEN_NAME


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def atomic_json(path, value):
    fd, temp = tempfile.mkstemp(prefix=path.name + ".", dir=path.parent)
    try:
        with os.fdopen(fd, "w") as f:
            json.dump(value, f, indent=2)
            f.write("\n")
            f.flush()
            os.fsync(f.fileno())
        os.replace(temp, path)
    finally:
        with contextlib.suppress(FileNotFoundError):
            os.unlink(temp)


class Cancellation:
    """Do not raise asynchronously in the interval between spawn and assignment."""
    signum = None

    def handler(self, signum, _frame):
        self.signum = self.signum or signum

    @contextlib.contextmanager
    def installed(self):
        signals = (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)
        previous = {s: signal.signal(s, self.handler) for s in signals}
        try:
            yield self
        finally:
            for s, handler in previous.items():
                signal.signal(s, handler)


def group_rss_kib(pgid):
    # macOS can stall while reading unrelated processes in a full snapshot.
    # Select the entire monitored group directly there; retain the same
    # bounded probe and fail closed on timeout or a genuine ps error.
    grouped = sys.platform == "darwin"
    command = (["ps", "-g", str(pgid), "-o", "pgid=,rss="] if grouped else
               ["ps", "-axo", "pgid=,rss="])
    try:
        result = subprocess.run(
            command, check=True, capture_output=True, text=True, timeout=10
        )
    except subprocess.CalledProcessError as exc:
        # BSD ps returns 1 with no output when the selected group has exited.
        if grouped and exc.returncode == 1 and not exc.stdout and not exc.stderr:
            return 0
        raise
    return sum(int(rss) for group, rss in
               (line.split() for line in result.stdout.splitlines())
               if int(group) == pgid)


def signal_group(pgid, sig):
    try:
        os.killpg(pgid, sig)
        return True
    except ProcessLookupError:
        return False


def stop_group(process):
    # The leader may have exited while a descendant still holds its pipes.
    group_error = None
    try:
        if signal_group(process.pid, signal.SIGTERM):
            until = time.monotonic() + 0.5
            while time.monotonic() < until:
                process.poll()
                if not signal_group(process.pid, 0):
                    break
                time.sleep(0.025)
            signal_group(process.pid, signal.SIGKILL)
    except BaseException as exc:
        group_error = exc
    finally:
        # A disappearing-group probe can fail after TERM already killed the
        # leader. Reap it even then, while preserving the original kill error.
        try:
            process.wait(timeout=2)
        except BaseException as exc:
            if group_error is None:
                raise RuntimeError("process group leader could not be reaped") from exc
            group_error.add_note(f"Additional reaping failure: {type(exc).__name__}: {exc}")
    if group_error is not None:
        raise group_error


def run_monitored(command, cwd, log_path, *, rss_limit_mb, seconds,
                  log_limit_bytes, cancellation, lock_fd=None,
                  rss_probe=group_rss_kib, on_started=None):
    """Small testable supervisor: every path after Popen cleans the group."""
    started, peak, written = time.monotonic(), 0, 0
    process, reason, code = None, None, None
    try:
        with log_path.open("wb") as log, selectors.DefaultSelector() as selector:
            process = subprocess.Popen(command, cwd=cwd, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, start_new_session=True,
                pass_fds=(() if lock_fd is None else (tuple(lock_fd) if isinstance(lock_fd, tuple) else (lock_fd,))))
            os.set_blocking(process.stdout.fileno(), False)
            selector.register(process.stdout, selectors.EVENT_READ)
            if on_started:
                on_started(process.pid)
            next_probe = started
            while True:
                now = time.monotonic()
                if cancellation.signum:
                    reason = f"interrupted by signal {cancellation.signum}"
                    break
                if now - started > seconds:
                    reason = "wall-time limit exceeded"
                    break
                if now >= next_probe:
                    rss = rss_probe(process.pid)
                    peak = max(peak, rss)
                    if rss > rss_limit_mb * 1024:
                        reason = "process-group RSS limit exceeded"
                        break
                    next_probe = time.monotonic() + 0.1
                for key, _ in selector.select(timeout=0.05):
                    chunk = os.read(key.fd, 65536)
                    if not chunk:
                        selector.unregister(key.fileobj)
                        continue
                    remaining = log_limit_bytes - written
                    log.write(chunk[:remaining])
                    written += min(len(chunk), remaining)
                    if len(chunk) > remaining:
                        reason = "log-output limit exceeded"
                        break
                if reason:
                    break
                code = process.poll()
                if code is not None:
                    # Drain ready tail bytes, never wait for a descendant's pipe.
                    while True:
                        try:
                            chunk = os.read(process.stdout.fileno(), 65536)
                        except BlockingIOError:
                            break
                        if not chunk:
                            break
                        remaining = log_limit_bytes - written
                        log.write(chunk[:remaining])
                        written += min(len(chunk), remaining)
                        if len(chunk) > remaining:
                            reason = "log-output limit exceeded"
                            break
                    break
    except BaseException as exc:
        reason = f"monitor error: {type(exc).__name__}: {exc}"
    finally:
        if process is not None:
            try:
                stop_group(process)
            except BaseException as exc:
                reason = f"{reason or ''}; cleanup error: {type(exc).__name__}: {exc}"
            code = process.poll()
            process.stdout.close()
    return {"returncode": code, "reason": reason,
            "peak_rss_mib": round(peak / 1024, 2),
            "seconds": round(time.monotonic() - started, 2), "log_bytes": written,
            "child_pgid": None if process is None else process.pid}


def direct_imports(source):
    imports, depth, pending = [], 0, ""
    with source.open() as f:
        for line in f:
            clean, i = [], 0
            while i < len(line):
                pair = line[i:i + 2]
                if pair == "/-":
                    depth += 1; i += 2
                elif depth and pair == "-/":
                    depth -= 1; i += 2
                elif depth:
                    i += 1
                elif pair == "--":
                    break
                else:
                    clean.append(line[i]); i += 1
            text = "".join(clean).strip()
            if not text or text in ("module", "prelude"):
                continue
            if pending:
                text = pending + " " + text
                pending = ""
            if re.fullmatch(r"(?:(?:public|private)\s+)?(?:meta\s+)?import(?:\s+all)?", text):
                pending = text
                continue
            # Lean 4.35 permits both `meta import` and `import all`.  These
            # modifiers are not module names and must not truncate the header.
            match = re.fullmatch(r"(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+)", text)
            if not match:
                if re.match(r"(?:(?:public|private)\s+)?(?:meta\s+)?import\b", text):
                    raise ValueError(f"unsupported import syntax in {source}: {text}")
                break
            names = match.group(1).split()
            if not all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*", n)
                       for n in names):
                raise ValueError(f"unsupported module name in {source}: {text}")
            imports.extend(names)
    if pending:
        raise ValueError(f"unfinished import syntax in {source}: {pending}")
    return imports


def flatten_options(table, prefix=""):
    out = {}
    for key, value in table.items():
        name = prefix + key
        if isinstance(value, dict):
            out.update(flatten_options(value, name + "."))
        elif isinstance(value, bool):
            out[name] = "true" if value else "false"
        elif isinstance(value, (int, str)):
            out[name] = str(value)
        else:
            raise ValueError(f"unsupported leanOptions value for {name}")
    return out


def in_library(module, lib):
    """Lake library membership for the glob forms used by the compiled packages."""
    for glob in lib.get("globs", lib.get("roots", [lib["name"]])):
        if glob.endswith((".*", ".+")):
            base = glob[:-2]
            if module == base or module.startswith(base + "."):
                return True
        elif re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*", glob):
            if module == glob:
                return True
        else:
            raise ValueError(f"unsupported library glob {glob!r}")
    return False


def package_lean_options(package_root, module):
    """Package-level leanOptions, then those of libraries containing the module (Lake's order)."""
    config = package_root / "lakefile.toml"
    if not config.is_file():
        raise ValueError(f"compiled package needs lakefile.toml: {package_root}")
    data = tomllib.loads(config.read_text())
    options = flatten_options(data.get("leanOptions", {}))
    for lib in data.get("lean_lib", []):
        if "leanOptions" in lib and in_library(module, lib):
            options.update(flatten_options(lib["leanOptions"]))
    return options


MAX_MB = 36 * 1024
LONG_SECONDS = 10800
LONG_MODULES = frozenset(f"Certificates.Kernel.Sporadic.{d}.Data" for d in ("ONC", "ON3", "ON4", "ON8"))


def seconds_ceiling(module):
    return LONG_SECONDS if module in LONG_MODULES else 3600


def locate_module(module, package_roots):
    """(package name, package root, source) for a module of the project or a compiled package."""
    relative = Path(module.replace(".", "/")).with_suffix(".lean")
    hits = [(name, root) for name, root in package_roots.items() if (root / relative).is_file()]
    # The project's links CFSG and Certificates (for AxiomMath's working-directory data paths) make a
    # package's source visible under the project root too: the same file, owned by the package.
    if len(hits) > 1:
        real = {(root / relative).resolve() for _, root in hits if _ != "<project>"}
        hits = [h for h in hits if h[0] != "<project>" or (h[1] / relative).resolve() not in real]
    if len(hits) > 1:
        raise ValueError(f"module {module} has a source in more than one package: {[h[0] for h in hits]}")
    if not hits:
        return None
    name, root = hits[0]
    return name, root, root / relative


def fingerprints_unchanged(files):
    return all(Path(path).is_file() and digest(Path(path)) == sha for path, sha in files.items())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", help="Lean source relative to the selected project")
    parser.add_argument("--project-dir", type=Path,
                        help="Isolated Lake project (default: this repository's formal/)")
    parser.add_argument("--lane", type=int, choices=range(1, MAX_LANES + 1), default=1, metavar="1..16",
                        help="1 (default): formal/.lake/one-lean-compiler.lock; k: formal/.lake/lane<k>-compiler.lock")
    parser.add_argument("--package", action="append", default=[],
                        help="Compiled dependency under .lake/packages; repeat for several")
    parser.add_argument("--execute-main", action="store_true",
                        help="Run a Lean utility's main under the same caps; emits no proof object")
    parser.add_argument("--run-arg", action="append", default=[],
                        help="Argument to an executed Lean utility; repeat for multiple arguments")
    parser.add_argument("--log-dir", type=Path, required=True)
    parser.add_argument("--cwd-project", action="store_true",
                        help="run Lean from the project root even for a package module, as `lake build` "
                             "from the project does (default: the package root)")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--memory-mb", type=int, default=MAX_MB)
    parser.add_argument("--rss-limit-mb", type=int, default=MAX_MB)
    parser.add_argument("--seconds", type=int, default=900)
    parser.add_argument("--log-limit-mb", type=int, default=16)
    parser.add_argument("--native-emit-c", action="store_true",
                        help="Opt in: emit C with the checked object under the same supervisor")
    parser.add_argument("--native-plugin-manifest", type=Path,
                        help="Opt in: exact guarded native plugin inputs (no build scheduling)")
    args = parser.parse_args()
    if args.execute_main and args.native_emit_c:
        parser.error("native C emission requires proof-check mode")
    if args.run_arg and not args.execute_main:
        parser.error("--run-arg requires --execute-main")
    if not 64 <= args.memory_mb <= MAX_MB:
        parser.error(f"--memory-mb must be between 64 and {MAX_MB}")
    if not args.memory_mb <= args.rss_limit_mb <= MAX_MB:
        parser.error(f"--rss-limit-mb must be at least the allocator limit and at most {MAX_MB}")
    if not 1 <= args.seconds <= LONG_SECONDS:
        parser.error(f"--seconds must be between 1 and {LONG_SECONDS}")
    if not 1 <= args.log_limit_mb <= 64:
        parser.error("--log-limit-mb must be between 1 and 64")
    formal = args.project_dir.resolve() if args.project_dir else FORMAL.resolve()
    if args.project_dir and (not (formal / "lean-toolchain").is_file() or
                            not any((formal / name).is_file() for name in
                                    ("lakefile.lean", "lakefile.toml"))):
        parser.error("--project-dir must have lean-toolchain and a Lake configuration")
    package_roots = {"<project>": formal}
    for name in args.package:
        if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9-]*", name):
            parser.error("--package must be a plain package directory name")
        root = (formal / ".lake/packages" / name)
        if root.is_symlink() or not root.resolve().is_relative_to(formal) or not root.is_dir():
            parser.error(f"--package {name} must be a real directory inside the project")
        package_roots[name] = root.resolve()
    source = (formal / args.source).resolve()
    if not source.is_relative_to(formal) or source.suffix != ".lean" or not source.is_file():
        parser.error("source must be an existing .lean file inside the selected project")
    owners = [(n, r) for n, r in package_roots.items() if n != "<project>" and source.is_relative_to(r)]
    if not owners and source.is_relative_to(formal / ".lake"):
        parser.error("a source under .lake must belong to a --package")
    package_name, package_root = owners[0] if owners else ("<project>", formal)
    module_path = source.relative_to(package_root).with_suffix("")
    module_name = ".".join(module_path.parts)
    if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*", module_name):
        parser.error(f"unsupported module name {module_name}")
    if args.seconds > seconds_ceiling(module_name):
        parser.error(f"--seconds above 3600 is allowed only for {sorted(LONG_MODULES)}")
    if locate_module(module_name, package_roots)[1] != package_root:
        parser.error("module resolves to another package")
    logs = args.log_dir.resolve()
    if logs.is_relative_to(ROOT) or logs.is_relative_to(formal):
        parser.error("logs must be outside the repository and the selected project")
    logs.mkdir(parents=True, exist_ok=True)
    relative = source.relative_to(formal)
    tag = module_name
    if args.execute_main:
        tag += ".execution"
    output = package_root / ".lake/build/lib/lean" / module_path.with_suffix(".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    if not output.parent.resolve().is_relative_to(formal):
        parser.error("object directory must resolve inside the project")
    lean_options = package_lean_options(package_root, module_name)
    # the locks belong to this repository's formal/ (also when --project-dir selects another project)
    lock_path = FORMAL / LANE_LOCK_NAMES[args.lane]
    sched_lock_path, sched_token = FORMAL / SCHED_LOCK_NAME, FORMAL / SCHED_TOKEN_NAME
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    cancellation = Cancellation()
    receipt = {"schema": 2, "source": str(relative), "success": False,
               "mode": "execution" if args.execute_main else "check",
               "status": "waiting", "reason": None,
               "memory_mb": args.memory_mb, "rss_limit_mb": args.rss_limit_mb,
               "log_limit_bytes": args.log_limit_mb * 1024 * 1024,
               "rss_enforcement": "sampled watchdog, nominal 0.1s interval; not an OS hard allocation limit",
               "proof_boundary": "Current source and direct local object/source fingerprints only. Schema-2 dependency receipts in this log directory are validated. Other local dependencies are legacy/unverified; their existing objects do not certify current source correspondence. External/transitive installed object contents are not recursively verified.",
               "runner_sha256": digest(Path(__file__)),
               "project_dir": str(formal), "compiler_lock": str(lock_path.resolve()),
               "module": module_name, "package": package_name, "lane": args.lane,
               "compiled_packages": sorted(package_roots), "lean_options": lean_options,
               "environment": {k: os.environ.get(k) for k in
                               ("LEAN_PATH", "LEAN_SRC_PATH", "ELAN_TOOLCHAIN", "ELAN_HOME")}}
    if args.execute_main:
        receipt["proof_boundary"] = "Utility execution only; no checked proof object is emitted or replaced."
        receipt["run_args"] = args.run_arg
    sched_lock_path.parent.mkdir(parents=True, exist_ok=True)
    with cancellation.installed(), lock_path.open("a+") as lock, sched_lock_path.open("a+") as sched_lock:
        try:
            fcntl.flock(sched_lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            receipt["scheduler"] = "manual check (scheduler lock held)"
        except BlockingIOError:
            token = os.environ.get("BUILD_LEAN_TOKEN")
            if not token or not sched_token.is_file() or sched_token.read_text().strip() != token:
                print("scripts/build_lean.py is running; checks need its token", file=sys.stderr, flush=True)
                return 2
            receipt["scheduler"] = "scripts/build_lean.py"
        print("Waiting for the shared single-compiler lock", flush=True)
        while True:
            if cancellation.signum:
                return 128 + cancellation.signum
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except BlockingIOError:
                time.sleep(0.1)
        # Invalidate any old PASS before operations that can fail. The existing
        # object remains a last-known artifact, not a successful current attempt.
        receipt.update(status="checking", source_sha256=digest(source))
        atomic_json(logs / (tag + ".json"), receipt)
        try:
            group_rss_kib(os.getpgrp())  # Fail closed before launching the compiler.
            imports, dependency_sources, legacy = {}, {}, []
            for module in direct_imports(source):
                located = locate_module(module, package_roots)
                if located is None:
                    continue
                _, dep_root, dep_source = located
                obj = dep_root / ".lake/build/lib/lean" / Path(module.replace(".", "/")).with_suffix(".olean")
                if not obj.is_file() or not dep_source.is_file():
                    raise ValueError(f"missing local dependency source/object: {module}")
                objects = [obj, Path(str(obj) + ".private"), Path(str(obj) + ".server")]
                hashes = {str(p): digest(p) for p in objects if p.is_file()}
                imports.update(hashes)
                dependency_sources[str(dep_source)] = digest(dep_source)
                dep_receipt = logs / (module + ".json")
                previous = json.loads(dep_receipt.read_text()) if dep_receipt.is_file() else {}
                if previous.get("schema") == 2:
                    if (previous.get("mode", "check") != "check" or not previous.get("success") or
                            previous.get("source_sha256") != dependency_sources[str(dep_source)] or
                            any(previous.get("output_hashes", {}).get(p) != h for p, h in hashes.items()) or
                            not fingerprints_unchanged(previous.get("import_olean_hashes", {})) or
                            not fingerprints_unchanged(previous.get("dependency_source_sha256", {})) or
                            not fingerprints_unchanged(previous.get("native_plugin_inputs", {}))):
                        raise ValueError(f"stale or unsuccessful checked dependency: {module}")
                else:
                    legacy.append(module)
            toolchain = {str(p): digest(p) for p in
                         [d / n for d in dict.fromkeys((formal, package_root))
                          for n in ("lean-toolchain", "lake-manifest.json",
                                    "lakefile.lean", "lakefile.toml")] if p.is_file()}
            receipt.update(import_olean_hashes=imports, dependency_source_sha256=dependency_sources,
                           legacy_unverified_dependencies=legacy, toolchain_fingerprints=toolchain)
            native_inputs, native_plugins = {}, []
            if args.native_plugin_manifest:
                manifest_path = args.native_plugin_manifest.resolve()
                manifest = json.loads(manifest_path.read_text())
                if manifest.get("schema") != "selected-native-plugins-v1":
                    raise ValueError("unsupported native plugin manifest")
                native_inputs[str(manifest_path)] = digest(manifest_path)
                seen_plugins = set()
                for item in manifest["plugins"]:
                    plugin = Path(item["path"]).resolve()
                    if not plugin.is_file() or digest(plugin) != item["sha256"]:
                        raise ValueError("missing or mismatched native plugin")
                    if str(plugin) in seen_plugins:
                        raise ValueError("duplicate native plugin")
                    seen_plugins.add(str(plugin))
                    if not item.get("input_hashes"):
                        raise ValueError("native plugin requires nonempty provenance")
                    init = item["initializer"]
                    if not re.fullmatch(r"initialize_[A-Za-z_0-9]+", init):
                        raise ValueError("invalid explicit native initializer")
                    native_inputs[str(plugin)] = item["sha256"]
                    for name, expected in item["input_hashes"].items():
                        p = Path(name).resolve()
                        if not p.is_file() or digest(p) != expected:
                            raise ValueError("stale native input: " + str(p))
                        if str(p) in native_inputs and native_inputs[str(p)] != expected:
                            raise ValueError("conflicting native input fingerprint")
                        native_inputs[str(p)] = expected
                    native_plugins.append("--plugin=" + str(plugin) + "=" + init)
                receipt["native_plugin_inputs"] = native_inputs
            with tempfile.TemporaryDirectory(prefix="lean-check-", dir=output.parent) as temp:
                temporary = Path(temp) / output.name
                command = [args.lake, "-d", str(formal), "--no-cache", "env", "lean", "-M", str(args.memory_mb),
                           "-j", "1", "-R", str(package_root)]
                for name, value in lean_options.items():
                    command += ["-D", f"{name}={value}"]
                command += native_plugins
                if args.native_emit_c:
                    command += ["-c", str(Path(temp) / output.with_suffix(".c").name)]
                command += (["--run", str(source), *args.run_arg] if args.execute_main else
                            [str(source), "-o", str(temporary)])
                def started(pid):
                    receipt["child_pgid"] = pid
                    atomic_json(logs / (tag + ".json"), receipt)
                    print(f"Checking {relative}, pgid={pid}, allocator={args.memory_mb}MB, RSS threshold={args.rss_limit_mb}MB", flush=True)
                run_cwd = formal if args.cwd_project else package_root
                receipt["cwd"] = str(run_cwd)
                receipt.update(run_monitored(command, run_cwd, logs / (tag + ".log"),
                    rss_limit_mb=args.rss_limit_mb, seconds=args.seconds,
                    log_limit_bytes=receipt["log_limit_bytes"], cancellation=cancellation,
                    lock_fd=(lock.fileno(), sched_lock.fileno()), on_started=started))
                unchanged = fingerprints_unchanged({str(source): receipt["source_sha256"],
                                                    **imports, **dependency_sources, **toolchain, **native_inputs})
                receipt["inputs_unchanged"] = unchanged
                if cancellation.signum:
                    receipt["reason"] = f"interrupted by signal {cancellation.signum}"
                if not unchanged:
                    receipt["reason"] = "input fingerprint changed during check"
                success = (receipt.get("returncode") == 0 and not receipt["reason"] and unchanged
                           and (args.execute_main or temporary.is_file())
                           and (not args.native_emit_c or (Path(temp) / output.with_suffix(".c").name).is_file()))
                if success and not args.execute_main:
                    artifacts = sorted(Path(temp).iterdir(), key=lambda p: p == temporary)
                    for artifact in artifacts:
                        artifact.replace(output.parent / artifact.name)
                    names = {p.name for p in artifacts}
                    for suffix in (".private", ".server"):
                        companion = Path(str(output) + suffix)
                        if companion.name not in names:
                            companion.unlink(missing_ok=True)
                    receipt["output_hashes"] = {str(output.parent / p.name): digest(output.parent / p.name)
                                                for p in artifacts}
                elif success:
                    receipt["output_hashes"] = {}
                elif not receipt["reason"]:
                    receipt["reason"] = "compiler failed or produced no object"
                receipt["success"] = success
        except BaseException as exc:
            receipt.update(success=False, reason=f"{type(exc).__name__}: {exc}")
        finally:
            if cancellation.signum:
                receipt.update(success=False, reason=f"interrupted by signal {cancellation.signum}")
            receipt["status"] = "complete"
            atomic_json(logs / (tag + ".json"), receipt)
        print(json.dumps(receipt), flush=True)
        return (128 + cancellation.signum) if cancellation.signum else (0 if receipt["success"] else 1)


if __name__ == "__main__":
    raise SystemExit(main())
