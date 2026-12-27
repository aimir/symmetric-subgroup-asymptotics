"""Compile the Lean proof module by module, several at a time, within a memory budget.

usage: python3 -B scripts/build_lean.py <graph.json> --log-dir <dir> --lake <lake>
           [--lanes 8] [--seconds 3600] [--long M [--long-seconds 10800]]...
           [--target M]... [--max-modules N]
           [--min-free-gib 6] [--min-available-gib 6] [--total-rss-limit-mib 40960]
           [--retry-failed] [--retry M]... [--dry-run]

This is for a machine with too little memory for `lake build`: it compiles the modules of
a graph written by scripts/plan_lean.py, each by one call of scripts/check_lean.py (one
Lean thread, a wall timeout, allocator and RSS limits of check_lean.MAX_MB). Nothing else
runs Lean while it runs.

- At most --lanes compilations at once (default 8, at most the checker's MAX_LANES = 16):
  lane k holds the checker's lock of lane k (formal/.lake/one-lean-compiler.lock for lane
  1, formal/.lake/lane<k>-compiler.lock otherwise). A module starts only after all its
  imports compiled successfully in the current state (see "State" below).
- No two compilations write the same module: a module is in at most one lane at a time;
  this process is the only build (it holds formal/.lake/build-lean.lock while it runs);
  separate checks need the token it publishes, so they cannot run beside it; and it
  refuses to start while the lock of one of its lanes is held.
- Memory, not the number of lanes, limits how many compilations run. Every 0.5 s it
  samples the RSS of each compilation's process group. A module starts only if the
  running compilations, each counted at the larger of its sampled RSS and its expected
  peak, plus the module's expected peak stay within --total-rss-limit-mib (default
  40 GiB, for a 48 GiB machine: the rest is for the system and other programs). A
  module's expected peak is the larger of the graph's estimate (est_mib) and its last
  peak in the ledger. If the sampled total still passes the limit, it stops the newest
  compilation and reruns it later alone (nothing else starts while a module runs alone).
  The checker holds a single compilation under its own limit.
- Memory of the machine: no compilation starts while the system has less than
  --min-available-gib available (macOS: kern.memorystatus_level of hw.memsize; Linux:
  MemAvailable).
- Disk: no compilation starts while the volume has less than --min-free-gib free.
- A failed module is not retried (unless --retry-failed, `--retry M`, or its source
  changes); the modules importing it are reported as blocked. Memory and time failures
  are listed separately.
- Each `--long M` gets `--long-seconds` (default 10800) instead of --seconds; M must be one
  of the checker's LONG_MODULES. Its last failure is retried if it ran out of time under
  a shorter limit.
- Stop: create formal/.lake/build-lean.stop (finish the running compilations, then exit),
  or send SIGTERM/SIGINT (stop the running compilations now; they rerun next time).

State, recomputed at every start from the ledger and the checker's receipts: a module is
up to date when its last ledger row is a success for its current source hash, its receipt
agrees, its object has not changed since, every import is up to date, and every import
finished before this module started. Editing a source therefore rebuilds that module and
everything above it, and nothing else. (A receipt alone hashes direct imports only.)

Files, all in --log-dir, outside the repository: the checker's receipts and logs,
sched_ledger.jsonl (one row per finished compilation), sched_status.json (every 10 s),
sched_summary.json (at exit), sched_out/<module>.out (checker output).
"""
import argparse
import fcntl
import hashlib
import heapq
import importlib.util
import json
import os
import secrets
import shutil
import signal
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECKER = HERE / "check_lean.py"
LOCK_DIR = HERE.parent / "formal/.lake"
_spec = importlib.util.spec_from_file_location("check_lean", CHECKER)
checker = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(checker)


def wall_limit(args, m):
    return args.long_seconds if m in args.long else args.seconds


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def read_json(path):
    try:
        return json.loads(Path(path).read_text())
    except (OSError, ValueError):
        return None


def atomic_write(path, text):
    tmp = Path(str(path) + ".tmp")
    tmp.write_text(text)
    os.replace(tmp, path)


def available_gib():
    """Memory the system can still hand out, in GiB, or None where it cannot be read."""
    try:
        if sys.platform == "darwin":
            out = subprocess.run(["sysctl", "-n", "kern.memorystatus_level", "hw.memsize"], check=True,
                                 capture_output=True, text=True, timeout=10).stdout.split()
            return int(out[0]) / 100 * int(out[1]) / 2**30
        with open("/proc/meminfo") as f:
            for line in f:
                if line.startswith("MemAvailable:"):
                    return int(line.split()[1]) / 2**20
    except (OSError, ValueError, IndexError, subprocess.SubprocessError):
        pass
    return None


def first_error(log):
    try:
        with open(log, errors="replace") as f:
            for line in f:
                if "error" in line:
                    return line.strip()[:300]
    except OSError:
        pass
    return ""


def classify(rec, log):
    reason = rec.get("reason") or ""
    if "RSS limit" in reason:
        return "memory"
    if "wall-time" in reason:
        return "time"
    try:
        text = Path(log).read_text(errors="replace")[-4000:]
    except OSError:
        text = ""
    if "out of memory" in text or "memory limit" in text:
        return "memory"
    if "deterministic) timeout" in text or "heartbeats" in text:
        return "heartbeats"
    return "error"


class Run:
    def __init__(self, module, lane, proc, out, sha, solo, started):
        self.module, self.lane, self.proc, self.out, self.sha, self.solo = module, lane, proc, out, sha, solo
        self.started = started
        self.stopped_by = None
        self.rss_kib = 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("graph")
    ap.add_argument("--log-dir", type=Path, required=True)
    ap.add_argument("--lake", required=True)
    ap.add_argument("--lanes", type=int, default=8)
    ap.add_argument("--seconds", type=int, default=3600)
    ap.add_argument("--long", action="append", default=[])
    ap.add_argument("--long-seconds", type=int, default=checker.LONG_SECONDS)
    ap.add_argument("--target", action="append", default=[])
    ap.add_argument("--max-modules", type=int)
    ap.add_argument("--min-free-gib", type=float, default=6.0)
    ap.add_argument("--min-available-gib", type=float, default=6.0)
    ap.add_argument("--total-rss-limit-mib", type=int, default=40 * 1024)
    ap.add_argument("--retry-failed", action="store_true")
    ap.add_argument("--retry", action="append", default=[])
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--checker", type=Path, default=CHECKER, help="tests only")
    ap.add_argument("--lock-dir", type=Path, default=LOCK_DIR, help="tests only")
    args = ap.parse_args()
    if not 1 <= args.lanes <= checker.MAX_LANES:
        ap.error(f"--lanes must be between 1 and {checker.MAX_LANES} (the checker's lanes)")
    if not 1 <= args.seconds <= 3600:
        ap.error("--seconds must be between 1 and 3600 (the checker's ceiling)")
    if not args.seconds <= args.long_seconds <= checker.LONG_SECONDS:
        ap.error(f"--long-seconds must be between --seconds and {checker.LONG_SECONDS}")
    real = args.checker.resolve() == CHECKER.resolve()
    if real and not set(args.long) <= checker.LONG_MODULES:
        ap.error(f"--long modules must be among the checker's {sorted(checker.LONG_MODULES)}")
    if real and args.lock_dir.resolve() != LOCK_DIR.resolve():
        ap.error("the real checker reads its token from formal/.lake; --lock-dir is for tests")
    if real:
        lane_locks = {k: checker.LANE_LOCKS[k] for k in range(1, args.lanes + 1)}
        sched_lock, token_path = checker.SCHED_LOCK, checker.SCHED_TOKEN
    else:
        lane_locks = {k: args.lock_dir / f"lane{k}.lock" for k in range(1, args.lanes + 1)}
        sched_lock, token_path = args.lock_dir / "build-lean.lock", args.lock_dir / "build-lean.token"
    stop_file = args.lock_dir / "build-lean.stop"

    graph = json.loads(Path(args.graph).read_text())
    project = Path(graph["project"])
    packages = graph["packages"]
    nodes = graph["nodes"]
    for m in args.long:
        if m not in nodes:
            ap.error(f"--long {m}: not a module of the graph")
    long_set = set(args.long)
    logs = args.log_dir.resolve()
    if logs.is_relative_to(checker.ROOT) or logs.is_relative_to(project.resolve()):
        ap.error("logs must be outside the repositories")
    (logs / "sched_out").mkdir(parents=True, exist_ok=True)
    ledger_path = logs / "sched_ledger.jsonl"

    # targets: all modules, or only the closure of --target
    if args.target:
        for t in args.target:
            if t not in nodes:
                ap.error(f"unknown target {t}")
        wanted, stack = set(), list(args.target)
        while stack:
            m = stack.pop()
            if m not in wanted:
                wanted.add(m)
                stack.extend(nodes[m]["imports"])
    else:
        wanted = set(nodes)
    targets = wanted
    imports = {m: nodes[m]["imports"] for m in targets}
    users = {m: [] for m in targets}
    for m in targets:
        for i in imports[m]:
            users[i].append(m)

    # topological order (Kahn)
    indeg = {m: len(imports[m]) for m in targets}
    order, queue = [], sorted(m for m in targets if indeg[m] == 0)
    while queue:
        m = queue.pop()
        order.append(m)
        for u in users[m]:
            indeg[u] -= 1
            if indeg[u] == 0:
                queue.append(u)
    if len(order) != len(targets):
        ap.error("import cycle in the graph")

    crit = {}
    for m in reversed(order):
        est = max(nodes[m]["est_s"], args.long_seconds / 2) if m in long_set else nodes[m]["est_s"]
        crit[m] = est + max((crit[u] for u in users[m]), default=0.0)

    with open(sched_lock, "a+") as lockf:
        try:
            fcntl.flock(lockf, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print("another scheduler or a manual check holds", sched_lock, file=sys.stderr)
            return 2
        for k, path in lane_locks.items():
            path.parent.mkdir(parents=True, exist_ok=True)
            with open(path, "a+") as lf:
                try:
                    fcntl.flock(lf, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    fcntl.flock(lf, fcntl.LOCK_UN)
                except BlockingIOError:
                    print(f"lane {k} lock is held ({path}): a compilation is running; not starting",
                          file=sys.stderr)
                    return 2
        token = secrets.token_hex(16)
        fd = os.open(token_path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
        with os.fdopen(fd, "w") as f:
            f.write(token + "\n")
        try:
            return schedule(args, project, packages, nodes, targets, imports, users, order,
                            crit, logs, ledger_path, lane_locks, stop_file, token)
        finally:
            token_path.unlink(missing_ok=True)


def schedule(args, project, packages, nodes, targets, imports, users, order, crit,
             logs, ledger_path, lane_locks, stop_file, token):
    srcsha = {m: sha256(project / nodes[m]["src"]) for m in order}
    last = {}
    if ledger_path.exists():
        for line in ledger_path.read_text().splitlines():
            try:
                r = json.loads(line)
                last[r["module"]] = r
            except (ValueError, KeyError):
                continue

    def object_path(m):
        n = nodes[m]
        root = project if n["pkg"] == "<project>" else project / ".lake/packages" / n["pkg"]
        return root / ".lake/build/lib/lean" / (m.replace(".", "/") + ".olean")

    def receipt_agrees(m, r):
        rc = read_json(logs / (m + ".json"))
        obj = object_path(m)
        return (rc is not None and rc.get("success") and rc.get("source_sha256") == srcsha[m]
                and obj.is_file() and obj.stat().st_mtime <= r["finished"] + 2)

    status, fin = {}, {}
    for m in order:
        r = last.get(m)
        imps_done = all(status[i] == "done" for i in imports[m])
        if (r and r.get("sha") == srcsha[m] and imps_done
                and all(fin[i] <= r["started"] for i in imports[m])):
            if r["status"] == "ok" and receipt_agrees(m, r):
                status[m], fin[m] = "done", r["finished"]
                continue
            longer = (m in args.long and r["status"] == "fail" and r.get("class") == "time"
                      and (r.get("seconds") or 0) < wall_limit(args, m) - 60)
            if r["status"] == "fail" and not args.retry_failed and not longer and m not in args.retry:
                status[m] = "failed"
                continue
        status[m] = "pending"

    expected = {m: max(float(nodes[m].get("est_mib") or 0), float((last.get(m) or {}).get("peak_rss_mib") or 0))
                for m in order}
    heap, queued = [], set()

    def push_if_ready(m):
        if status[m] == "pending" and m not in queued and all(status[i] == "done" for i in imports[m]):
            heapq.heappush(heap, (-crit[m], m))
            queued.add(m)

    for m in order:
        push_if_ready(m)

    def blocked_set():
        out = set()
        for m in order:
            if status[m] == "pending" and any(status[i] == "failed" or i in out for i in imports[m]):
                out.add(m)
        return out

    def counts():
        c = {"done": 0, "failed": 0, "pending": 0}
        for m in targets:
            c[status[m]] = c.get(status[m], 0) + 1
        b = blocked_set()
        c["blocked"] = len(b)
        c["pending"] -= len(b)
        return c, b

    c, _ = counts()
    print(f"targets {len(targets)} | {c} | ready {len(heap)} | expected compile hours "
          f"{round(sum(nodes[m]['est_s'] for m in targets if status[m] == 'pending') / 3600, 1)}", flush=True)
    if args.dry_run:
        for neg, m in heapq.nsmallest(20, heap):
            print(f"  ready {m}  critical path {round(-neg / 3600, 2)} h")
        return 0

    stop_signal = []

    def on_signal(signum, _frame):
        stop_signal.append(signum)

    for s in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(s, on_signal)

    running, solo = {}, set()
    finished_now = 0
    fatal = None
    paused = None
    last_status = last_monitor = 0.0
    recent = []

    def reserved_mib():
        return sum(max(r.rss_kib / 1024, expected[r.module]) for r in running.values())

    def start(m, lane):
        env = dict(os.environ, BUILD_LEAN_TOKEN=token)
        cmd = [sys.executable, "-B", str(args.checker), nodes[m]["src"], "--lane", str(lane),
               "--project-dir", str(project), "--log-dir", str(logs), "--lake", args.lake,
               "--memory-mb", str(checker.MAX_MB), "--rss-limit-mb", str(checker.MAX_MB),
               "--seconds", str(wall_limit(args, m))]
        for p in packages:
            cmd += ["--package", p]
        out = logs / "sched_out" / (m + ".out")
        sha = sha256(project / nodes[m]["src"])
        t0 = time.time()
        with open(out, "wb") as f:
            proc = subprocess.Popen(cmd, cwd=str(HERE.parent), stdout=f, stderr=subprocess.STDOUT, env=env,
                                    start_new_session=True)
        running[lane] = Run(m, lane, proc, out, sha, m in solo, t0)

    def finish(run, code):
        nonlocal finished_now, fatal
        m = run.module
        rpath = logs / (m + ".json")
        # only a receipt written by this run counts (an older one may exist for this module)
        rc = (read_json(rpath) or {}) if rpath.exists() and rpath.stat().st_mtime >= run.started else {}
        now_sha = sha256(project / nodes[m]["src"])
        ok = (code == 0 and rc.get("status") == "complete" and rc.get("success")
              and rc.get("source_sha256") == run.sha == now_sha)
        if ok:
            st = "ok"
        elif run.stopped_by or now_sha != run.sha or "interrupted" in (rc.get("reason") or ""):
            st = "interrupted"
        elif not rc:
            # the checker refused (usage error, missing token) before writing a receipt:
            # a configuration problem, so start nothing more
            st = "interrupted"
            fatal = f"checker exited {code} without a receipt for {m}; see {run.out}"
            print(time.strftime("%H:%M:%S"), "FATAL:", fatal, flush=True)
        else:
            st = "fail"
            if rc.get("status") != "complete":
                rc["reason"] = f"checker ended without a final receipt (exit code {code})"
        log = logs / (m + ".log")
        rec = {"module": m, "status": st, "lane": run.lane, "started": run.started,
               "finished": time.time(), "seconds": rc.get("seconds"), "peak_rss_mib": rc.get("peak_rss_mib"),
               "reason": rc.get("reason") or run.stopped_by, "sha": run.sha}
        if st == "fail":
            rec["error"] = first_error(log)
            rec["class"] = classify(rc, log)
        with open(ledger_path, "a") as f:
            f.write(json.dumps(rec) + "\n")
        expected[m] = max(expected[m], float(rec["peak_rss_mib"] or 0), run.rss_kib / 1024)
        if st == "ok":
            status[m], fin[m] = "done", rec["finished"]
            solo.discard(m)
            for u in users[m]:
                push_if_ready(u)
        elif st == "fail":
            status[m] = "failed"
            recent.append(rec)
        else:
            if run.stopped_by == "monitor":
                solo.add(m)
            if not stop_signal:
                queued.discard(m)
                push_if_ready(m)
        finished_now += 1
        print(time.strftime("%H:%M:%S"), st.upper() if st != "ok" else "ok", f"lane{run.lane}", m,
              rec["seconds"], rec["peak_rss_mib"], rec.get("class", ""), (rec.get("error") or "")[:160],
              flush=True)

    def write_status(final=False):
        c, b = counts()
        free = shutil.disk_usage(project).free / 2**30
        avail = available_gib()
        st = {"time": time.strftime("%Y-%m-%d %H:%M:%S"), "lanes": args.lanes, "counts": c,
              "ready": len(heap), "paused": paused, "disk_free_gib": round(free, 1),
              "available_gib": None if avail is None else round(avail, 1),
              "rss_mib": round(sum(r.rss_kib for r in running.values()) / 1024),
              "reserved_mib": round(reserved_mib()),
              "running": [{"module": r.module, "lane": r.lane, "solo": r.solo, "rss_mib": round(r.rss_kib / 1024),
                           "expected_mib": round(expected[r.module]),
                           "elapsed_s": round(time.time() - r.started)} for r in running.values()],
              "expected_remaining_hours": round(sum(nodes[m]["est_s"] for m in targets
                                                    if status[m] == "pending" and m not in b) / 3600 / args.lanes, 1),
              "recent_failures": recent[-20:]}
        atomic_write(logs / "sched_status.json", json.dumps(st, indent=1))
        if final:
            fails = [last_row for last_row in (json.loads(l) for l in ledger_path.read_text().splitlines())
                     if last_row["status"] == "fail" and status.get(last_row["module"]) == "failed"]
            seen, by_class = set(), {}
            for r in reversed(fails):
                if r["module"] in seen:
                    continue
                seen.add(r["module"])
                by_class.setdefault(r.get("class", "error"), []).append(
                    {"module": r["module"], "reason": r.get("reason"), "error": r.get("error"),
                     "peak_rss_mib": r.get("peak_rss_mib"), "seconds": r.get("seconds"),
                     "blocks": sum(1 for x in b if r["module"] in imports[x])})
            summary = {"counts": c, "failures": by_class, "blocked": sorted(b)}
            atomic_write(logs / "sched_summary.json", json.dumps(summary, indent=1))

    while True:
        for lane, run in list(running.items()):
            code = run.proc.poll()
            if code is not None:
                del running[lane]
                finish(run, code)
        if stop_signal:
            for run in running.values():
                run.stopped_by = f"scheduler stopped by signal {stop_signal[0]}"
                run.proc.send_signal(signal.SIGTERM)
            deadline = time.time() + 60
            while running and time.time() < deadline:
                for lane, run in list(running.items()):
                    code = run.proc.poll()
                    if code is not None:
                        del running[lane]
                        finish(run, code)
                time.sleep(0.2)
            if running:
                print("WARNING: checkers still running after 60 s:", [r.module for r in running.values()],
                      flush=True)
            break
        draining = (bool(fatal) or stop_file.exists() or
                    (args.max_modules is not None and finished_now + len(running) >= args.max_modules))
        if draining and not running:
            break
        if not running and not heap:
            break
        free = shutil.disk_usage(project).free / 2**30
        reasons = [f"disk free {free:.1f} GiB < {args.min_free_gib}"] if free < args.min_free_gib else []
        avail = available_gib()
        if avail is not None and avail < args.min_available_gib:
            reasons.append(f"memory available {avail:.1f} GiB < {args.min_available_gib}")
        new_paused = "; ".join(reasons) or None
        if new_paused and not paused:
            print(time.strftime("%H:%M:%S"), "PAUSED:", new_paused, flush=True)
        if paused and not new_paused:
            print(time.strftime("%H:%M:%S"), "resumed", flush=True)
        paused = new_paused
        while (not draining and not paused and heap and len(running) < args.lanes
               and not any(r.solo for r in running.values())):
            m = heap[0][1]
            if status[m] != "pending":
                heapq.heappop(heap)
                queued.discard(m)
                continue
            if running and (m in solo or reserved_mib() + expected[m] > args.total_rss_limit_mib):
                break
            heapq.heappop(heap)
            queued.discard(m)
            lane = next(k for k in sorted(lane_locks)[:args.lanes] if k not in running)
            start(m, lane)
            if args.max_modules is not None and finished_now + len(running) >= args.max_modules:
                draining = True
        now = time.time()
        if now - last_monitor >= 0.5 and running:
            last_monitor = now
            total = 0
            for run in running.values():
                rc = read_json(logs / (run.module + ".json")) or {}
                pg = rc.get("child_pgid") if rc.get("status") == "checking" else None
                if pg:
                    try:
                        run.rss_kib = checker.group_rss_kib(pg)
                    except Exception:
                        pass  # keep the last sample
                total += run.rss_kib
            if len(running) > 1 and total > args.total_rss_limit_mib * 1024:
                newest = max(running.values(), key=lambda r: r.started)
                newest.stopped_by = "monitor"
                newest.proc.send_signal(signal.SIGTERM)
                print(time.strftime("%H:%M:%S"), f"MONITOR: total RSS {total // 1024} MiB; stopping",
                      newest.module, "to rerun it alone", flush=True)
        if now - last_status >= 10:
            last_status = now
            write_status()
        time.sleep(0.5)
    write_status(final=True)
    c, _ = counts()
    print("finished:", c, flush=True)
    return 1 if fatal else 0


if __name__ == "__main__":
    raise SystemExit(main())
