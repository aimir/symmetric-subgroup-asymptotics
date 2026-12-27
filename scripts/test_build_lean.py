"""Tests for scripts/build_lean.py with a fake checker (no Lean runs), unit tests of helpers
in scripts/check_lean.py, and tests that the real checker refuses limits above its
ceilings and refuses to run beside a build. usage: python3 -B scripts/test_build_lean.py"""
import fcntl
import importlib.util
import json
import os
import signal
import subprocess
import sys
import tempfile
import textwrap
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCHED = HERE / "build_lean.py"
spec = importlib.util.spec_from_file_location("check_lean", HERE / "check_lean.py")
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)

FAKE = r'''
import argparse, fcntl, hashlib, json, os, signal, sys, time
from pathlib import Path
ap = argparse.ArgumentParser()
ap.add_argument("source"); ap.add_argument("--lane", type=int); ap.add_argument("--project-dir")
ap.add_argument("--log-dir"); ap.add_argument("--lake"); ap.add_argument("--memory-mb")
ap.add_argument("--rss-limit-mb"); ap.add_argument("--seconds"); ap.add_argument("--package", action="append")
a = ap.parse_args()
lock_dir = Path(os.environ["FAKE_LOCK_DIR"])
tok = (lock_dir / "build-lean.token").read_text().strip()
if os.environ.get("BUILD_LEAN_TOKEN") != tok:
    sys.exit(2)
project = Path(a.project_dir); src = project / a.source
if "REFUSE" in src.read_text():
    sys.exit(2)
parts = Path(a.source).parts
root = project / Path(*parts[:3]) if parts[0] == ".lake" else project
module = ".".join(src.relative_to(root).with_suffix("").parts)
graph = json.load(open(os.environ["FAKE_GRAPH"]))
logs = Path(a.log_dir)
def rec(**kw):
    d = {"schema": 2, "module": module, **kw}
    t = logs / (module + ".json.tmp"); t.write_text(json.dumps(d)); os.replace(t, logs / (module + ".json"))
def trace(ev):
    with open(os.environ["FAKE_TRACE"], "a") as f:
        f.write(json.dumps({"ev": ev, "m": module, "lane": a.lane, "t": time.time(),
                            "secs": int(a.seconds), "mem": int(a.memory_mb),
                            "rss": int(a.rss_limit_mb)}) + "\n")
with open(lock_dir / f"lane{a.lane}.lock", "a+") as lk:
    fcntl.flock(lk, fcntl.LOCK_EX)
    sha = hashlib.sha256(src.read_bytes()).hexdigest()
    stop = []
    signal.signal(signal.SIGTERM, lambda s, f: stop.append(s))
    rec(status="checking", source_sha256=sha, child_pgid=os.getpgrp(), success=False)
    trace("start")
    for i in graph["nodes"][module]["imports"]:
        n = graph["nodes"][i]
        r = project if n["pkg"] == "<project>" else project / ".lake/packages" / n["pkg"]
        o = r / ".lake/build/lib/lean" / (i.replace(".", "/") + ".olean")
        dr = json.loads((logs / (i + ".json")).read_text()) if (logs / (i + ".json")).exists() else {}
        if not o.exists() or not dr.get("success") or dr.get("status") != "complete":
            trace("bad-order"); rec(status="complete", success=False, source_sha256=sha,
                                     reason="missing local dependency source/object: " + i); sys.exit(1)
    text = src.read_text()
    secs = float(text.split("SLEEP=")[1].split()[0]) if "SLEEP=" in text else 0.2
    end = time.time() + secs
    while time.time() < end and not stop:
        time.sleep(0.02)
    if stop:
        trace("stopped"); rec(status="complete", success=False, source_sha256=sha,
                               reason="interrupted by signal 15"); sys.exit(143)
    if "TIMEOUT" in text and int(a.seconds) <= 3600:
        trace("fail"); rec(status="complete", success=False, source_sha256=sha, seconds=float(a.seconds),
                            reason="wall-time limit exceeded"); sys.exit(1)
    if "FAIL" in text:
        (logs / (module + ".log")).write_text("x.lean:1:0: error: boom\n")
        trace("fail"); rec(status="complete", success=False, source_sha256=sha, seconds=secs,
                            reason="compiler failed or produced no object"); sys.exit(1)
    o = root / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")
    o.parent.mkdir(parents=True, exist_ok=True); o.write_text(sha)
    trace("end"); rec(status="complete", success=True, source_sha256=sha, seconds=secs, peak_rss_mib=1.0)
'''


class Env:
    def __init__(self, spec_nodes, est_mib=100.0):
        """spec_nodes: module -> (pkg, imports, body); est_mib: each module's expected peak."""
        self.dir = Path(tempfile.mkdtemp(prefix="build-lean-test-"))
        self.project = self.dir / "proj"
        self.logs = self.dir / "logs"
        self.locks = self.dir / "lanes"
        for d in (self.project, self.logs, self.locks):
            d.mkdir()
        self.trace = self.dir / "trace.jsonl"
        self.fake = self.dir / "fake_checker.py"
        self.fake.write_text(FAKE)
        nodes = {}
        for m, (pkg, imps, body) in spec_nodes.items():
            root = self.project if pkg == "<project>" else self.project / ".lake/packages" / pkg
            src = root / (m.replace(".", "/") + ".lean")
            src.parent.mkdir(parents=True, exist_ok=True)
            src.write_text(body + "\n")
            nodes[m] = {"src": str(src.relative_to(self.project)), "pkg": pkg, "imports": imps,
                        "est_s": 1.0, "est_mib": est_mib, "hist": True}
        self.graph = self.dir / "graph.json"
        self.graph.write_text(json.dumps({"project": str(self.project), "packages": ["P"], "roots": [],
                                          "nodes": nodes,
                                          "missing_external": {}}))
        self.env = dict(os.environ, FAKE_LOCK_DIR=str(self.locks), FAKE_GRAPH=str(self.graph),
                        FAKE_TRACE=str(self.trace))

    def cmd(self, *extra):
        return [sys.executable, "-B", str(SCHED), str(self.graph), "--log-dir", str(self.logs),
                "--lake", "lake", "--checker", str(self.fake), "--lock-dir", str(self.locks),
                "--lanes", "2", "--min-available-gib", "0", "--min-free-gib", "0.1", *extra]

    def run(self, *extra, timeout=120):
        return subprocess.run(self.cmd(*extra), env=self.env, capture_output=True, text=True, timeout=timeout)

    def popen(self, *extra):
        return subprocess.Popen(self.cmd(*extra), env=self.env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)

    def events(self):
        if not self.trace.exists():
            return []
        return [json.loads(l) for l in self.trace.read_text().splitlines()]

    def edit(self, m, body):
        n = json.loads(self.graph.read_text())["nodes"][m]
        (self.project / n["src"]).write_text(body + "\n")

    def summary(self):
        return json.loads((self.logs / "sched_summary.json").read_text())


def graph_a(fail=None, sleep=0.3):
    # a small graph: chain A0..A3, a diamond B, package modules P.*
    g = {
        "P.Base": ("P", [], ""),
        "P.Mid": ("P", ["P.Base"], ""),
        "S.A0": ("<project>", ["P.Mid"], ""),
        "S.A1": ("<project>", ["S.A0"], ""),
        "S.A2": ("<project>", ["S.A1"], ""),
        "S.A3": ("<project>", ["S.A2"], ""),
        "S.B1": ("<project>", ["P.Base"], ""),
        "S.B2": ("<project>", ["P.Base"], ""),
        "S.B3": ("<project>", ["S.B1", "S.B2"], ""),
        "S.C1": ("<project>", [], ""),
        "S.C2": ("<project>", [], ""),
        "S.C3": ("<project>", [], ""),
        "S.Top": ("<project>", ["S.A3", "S.B3", "S.C1"], ""),
    }
    out = {}
    for m, (p, i, b) in g.items():
        body = f"SLEEP={sleep}"
        if m == fail:
            body += " FAIL"
        out[m] = (p, i, body)
    return out


def check_order(env, nodes):
    ev = env.events()
    assert not [e for e in ev if e["ev"] == "bad-order"], "a module started before its imports"
    state = {}
    for e in sorted(ev, key=lambda e: (e["t"], e["ev"] == "start")):
        if e["ev"] == "start":
            for i in nodes[e["m"]][1]:
                assert state.get(i) == "done", (e["m"], i, state.get(i))
            state[e["m"]] = "compiling"
        elif e["ev"] == "end":
            state[e["m"]] = "done"
        else:
            state[e["m"]] = "failed"
    # concurrency
    live, peak = 0, 0
    for e in sorted(ev, key=lambda e: e["t"]):
        if e["ev"] == "start":
            live += 1
        elif e["ev"] in ("end", "fail", "stopped"):
            live -= 1
        peak = max(peak, live)
    return peak


def started(env):
    return [e["m"] for e in env.events() if e["ev"] == "start"]


def test_basic_restart_edit():
    nodes = graph_a()
    env = Env(nodes)
    r = env.run()
    assert r.returncode == 0, r.stdout + r.stderr
    peak = check_order(env, nodes)
    assert peak == 2, peak
    assert sorted(started(env)) == sorted(nodes), started(env)
    lanes = {e["lane"] for e in env.events()}
    assert lanes == {1, 2}, lanes
    assert env.summary()["counts"]["done"] == len(nodes)
    # restart: nothing recompiled
    n0 = len(env.events())
    r = env.run()
    assert r.returncode == 0 and len(env.events()) == n0, r.stdout
    # edit a middle module: it and everything above recompile, nothing else
    env.edit("S.A1", "SLEEP=0.2 edited")
    r = env.run()
    again = started(env)[len([e for e in env.events()[:n0] if e["ev"] == "start"]):]
    assert sorted(again) == ["S.A1", "S.A2", "S.A3", "S.Top"], again
    check_order(env, nodes)


def test_failure_blocks_and_no_retry():
    nodes = graph_a(fail="S.B1")
    env = Env(nodes)
    r = env.run()
    assert r.returncode == 0, r.stdout + r.stderr
    s = env.summary()
    assert [f["module"] for f in s["failures"]["error"]] == ["S.B1"], s
    assert sorted(s["blocked"]) == ["S.B3", "S.Top"], s["blocked"]
    assert "S.B3" not in started(env) and "S.Top" not in started(env)
    assert s["counts"]["done"] == len(nodes) - 3
    # rerun: the failure is not retried
    n0 = len(started(env))
    env.run()
    assert len(started(env)) == n0
    # fix the source: it and the blocked modules compile
    env.edit("S.B1", "SLEEP=0.1")
    env.run()
    assert sorted(started(env)[n0:]) == ["S.B1", "S.B3", "S.Top"], started(env)[n0:]
    assert env.summary()["counts"]["done"] == len(nodes)


def test_long_seconds():
    nodes = graph_a()
    nodes["S.C1"] = ("<project>", [], "SLEEP=0.1 TIMEOUT")
    env = Env(nodes)
    env.run()
    s = env.summary()
    assert [f["module"] for f in s["failures"]["time"]] == ["S.C1"], s["failures"]
    assert s["blocked"] == ["S.Top"], s["blocked"]
    assert {e["secs"] for e in env.events() if e["ev"] == "start"} == {3600}
    n0 = len(env.events())
    env.run()  # a time failure is not retried without --long
    assert len(env.events()) == n0
    r = env.run("--long", "S.C1", "--long-seconds", "10800")
    assert r.returncode == 0, r.stdout + r.stderr
    new = [e for e in env.events()[n0:] if e["ev"] == "start"]
    assert sorted((e["m"], e["secs"]) for e in new) == [("S.C1", 10800), ("S.Top", 3600)], new
    assert env.summary()["counts"]["done"] == len(nodes)
    n1 = len(env.events())
    env.run("--long", "S.C1")  # nothing left to do
    assert len(env.events()) == n1
    for bad in (["--long", "S.C1", "--long-seconds", "10801"], ["--long", "S.Nope"],
                ["--long", "S.C1", "--long-seconds", "100"]):
        r = env.run(*bad)
        assert r.returncode == 2, (bad, r.stdout, r.stderr)


def test_retry_one():
    nodes = graph_a(fail="S.B1")
    nodes["S.C1"] = ("<project>", [], "SLEEP=0.1 FAIL")
    env = Env(nodes)
    env.run()
    n0 = len(started(env))
    env.run("--retry", "S.C1")  # only S.C1 is retried; it fails again
    assert started(env)[n0:] == ["S.C1"], started(env)[n0:]


def test_real_checker_seconds_ceiling():
    assert checker.seconds_ceiling("Certificates.Kernel.Sporadic.ONC.Data") == 10800
    assert checker.seconds_ceiling("Certificates.Kernel.Sporadic.ON5.Data") == 3600
    assert len(checker.LONG_MODULES) == 4
    # refused while parsing arguments, before any lock or Lean
    r = subprocess.run([sys.executable, "-B", str(HERE / "check_lean.py"),
                        "SymmetricSubgroupAsymptotics/Statements.lean", "--lane", "2",
                        "--project-dir", str(HERE.parent / "formal"), "--log-dir", tempfile.mkdtemp(),
                        "--seconds", "3601"],
                       capture_output=True, text=True, timeout=60)
    assert r.returncode == 2 and "allowed only for" in r.stderr, (r.returncode, r.stderr)


def test_memory_limits():
    nodes = graph_a()
    env = Env(nodes)
    r = env.run()
    assert r.returncode == 0, r.stdout + r.stderr
    assert len(started(env)) == len(nodes), started(env)
    assert {(e["mem"], e["rss"]) for e in env.events() if e["ev"] == "start"} == {(36 * 1024, 36 * 1024)}
    assert env.summary()["counts"]["done"] == len(nodes)


def test_real_checker_memory_ceiling():
    assert checker.MAX_MB == 36 * 1024
    for mem, rss in (("36865", "36865"), ("36864", "36865"), ("16384", "40000")):
        r = subprocess.run([sys.executable, "-B", str(HERE / "check_lean.py"),
                            "SymmetricSubgroupAsymptotics/Statements.lean", "--lane", "2",
                            "--project-dir", str(HERE.parent / "formal"), "--log-dir", tempfile.mkdtemp(),
                            "--seconds", "60",
                            "--memory-mb", mem, "--rss-limit-mb", rss],
                           capture_output=True, text=True, timeout=60)
        assert r.returncode == 2 and ("at most 36864" in r.stderr or "between 64 and 36864" in r.stderr), \
            (mem, rss, r.returncode, r.stderr)


def test_monitor_reruns_alone():
    # expected peaks of 0 let both start; their sampled RSS then passes the 1 MiB limit
    nodes = {"S.X": ("<project>", [], "SLEEP=4"), "S.Y": ("<project>", [], "SLEEP=4")}
    env = Env(nodes, est_mib=0.0)
    r = env.run("--total-rss-limit-mib", "1")
    assert r.returncode == 0, r.stdout + r.stderr
    assert "MONITOR" in r.stdout, r.stdout
    ev = env.events()
    stopped = [e["m"] for e in ev if e["ev"] == "stopped"]
    assert len(stopped) == 1, ev
    m = stopped[0]
    other = "S.Y" if m == "S.X" else "S.X"
    rerun_start = [e["t"] for e in ev if e["m"] == m and e["ev"] == "start"][-1]
    other_end = [e["t"] for e in ev if e["m"] == other and e["ev"] == "end"][-1]
    assert rerun_start >= other_end, "the stopped module must rerun alone"
    assert env.summary()["counts"]["done"] == 2


def test_more_lanes():
    nodes = {f"S.M{i}": ("<project>", [], "SLEEP=1.0") for i in range(10)}
    env = Env(nodes)
    r = env.run("--lanes", "4")
    assert r.returncode == 0, r.stdout + r.stderr
    assert check_order(env, nodes) == 4
    assert {e["lane"] for e in env.events()} == {1, 2, 3, 4}
    assert env.summary()["counts"]["done"] == 10
    for bad in ("0", "17"):
        r = env.run("--lanes", bad)
        assert r.returncode == 2 and "--lanes" in r.stderr, (bad, r.stderr)
    # the lock of each lane it would use is checked before starting
    env.edit("S.M0", "SLEEP=0.1 edited")
    with open(env.locks / "lane3.lock", "a+") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        n0 = len(started(env))
        r = env.run("--lanes", "4")
        assert r.returncode == 2 and len(started(env)) == n0, r.stderr
        r = env.run("--lanes", "2")
        assert r.returncode == 0 and started(env)[n0:] == ["S.M0"], r.stdout + r.stderr


def test_memory_admission():
    # four lanes, but three expected peaks of 400 MiB do not fit in 1000 MiB
    nodes = {f"S.M{i}": ("<project>", [], "SLEEP=0.6") for i in range(6)}
    env = Env(nodes, est_mib=400.0)
    r = env.run("--lanes", "4", "--total-rss-limit-mib", "1000")
    assert r.returncode == 0, r.stdout + r.stderr
    assert "MONITOR" not in r.stdout, r.stdout
    assert check_order(env, nodes) == 2
    assert env.summary()["counts"]["done"] == 6
    # a module expected above the limit still runs, alone
    env = Env({"S.Big": ("<project>", [], "SLEEP=0.3"), "S.Small": ("<project>", [], "SLEEP=0.3")},
              est_mib=600.0)
    r = env.run("--lanes", "4", "--total-rss-limit-mib", "1000")
    assert r.returncode == 0 and check_order(env, {"S.Big": (0, []), "S.Small": (0, [])}) == 1, r.stdout


def test_available_memory_guard():
    if build_lean_available_gib() is None:
        print("  (skipped: this system does not report available memory)")
        return
    nodes = {f"S.M{i}": ("<project>", [], "SLEEP=0.1") for i in range(3)}
    env = Env(nodes)
    p = env.popen("--min-available-gib", "1000000")
    time.sleep(1.5)
    (env.locks / "build-lean.stop").write_text("")
    out, _ = p.communicate(timeout=30)
    assert "PAUSED" in out and "memory available" in out and started(env) == [], out


def build_lean_available_gib():
    spec = importlib.util.spec_from_file_location("build_lean", SCHED)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.available_gib()


def test_refuses_when_lane_or_scheduler_lock_held():
    env = Env({"S.X": ("<project>", [], "")})
    for name in ("lane1.lock", "lane2.lock", "build-lean.lock"):
        with open(env.locks / name, "a+") as f:
            fcntl.flock(f, fcntl.LOCK_EX)
            r = env.run()
            assert r.returncode == 2, (name, r.stdout, r.stderr)
    assert started(env) == []


def test_stop_file_drains_and_signal_interrupts():
    nodes = {f"S.M{i}": ("<project>", [], "SLEEP=0.8") for i in range(6)}
    env = Env(nodes)
    p = env.popen()
    time.sleep(1.2)
    (env.locks / "build-lean.stop").write_text("")
    out, _ = p.communicate(timeout=60)
    assert p.returncode == 0, out
    done = [e["m"] for e in env.events() if e["ev"] == "end"]
    assert 2 <= len(done) < 6 and not [e for e in env.events() if e["ev"] == "stopped"], env.events()
    (env.locks / "build-lean.stop").unlink()
    # SIGTERM: running checks are stopped, recorded as interrupted, and rerun next time
    for m in nodes:
        env.edit(m, "SLEEP=3")
    p = env.popen()
    time.sleep(1.0)
    p.send_signal(signal.SIGTERM)
    out, _ = p.communicate(timeout=90)
    assert [e for e in env.events() if e["ev"] == "stopped"], out
    rows = [json.loads(l) for l in (env.logs / "sched_ledger.jsonl").read_text().splitlines()]
    assert any(r["status"] == "interrupted" for r in rows), rows
    r = env.run()
    assert env.summary()["counts"]["done"] == 6, r.stdout


def test_disk_guard_and_max_modules():
    nodes = {f"S.M{i}": ("<project>", [], "SLEEP=0.1") for i in range(5)}
    env = Env(nodes)
    p = subprocess.Popen(env.cmd()[:-2] + ["--min-free-gib", "1000000"], env=env.env,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    time.sleep(1.5)
    (env.locks / "build-lean.stop").write_text("")
    out, _ = p.communicate(timeout=30)
    assert "PAUSED" in out and started(env) == [], out
    (env.locks / "build-lean.stop").unlink()
    r = env.run("--max-modules", "2")
    assert len(started(env)) == 2, (started(env), r.stdout)


def test_refusal_is_fatal_and_old_receipts_ignored():
    nodes = {"S.Slow": ("<project>", [], "SLEEP=1.5"), "S.Bad": ("<project>", [], "REFUSE"),
             "S.Later": ("<project>", ["S.Slow"], "SLEEP=0.1")}
    env = Env(nodes)
    # an old successful receipt for S.Bad must not be taken for this run's
    (env.logs / "S.Bad.json").write_text(json.dumps({"status": "complete", "success": True}))
    old = time.time() - 3600
    os.utime(env.logs / "S.Bad.json", (old, old))
    r = env.run()
    assert r.returncode == 1 and "FATAL" in r.stdout, r.stdout
    assert started(env) == ["S.Slow"], started(env)          # S.Later is not started after the refusal
    assert [e["m"] for e in env.events() if e["ev"] == "end"] == ["S.Slow"]
    rows = [json.loads(l) for l in (env.logs / "sched_ledger.jsonl").read_text().splitlines()]
    assert {r["module"]: r["status"] for r in rows} == {"S.Slow": "ok", "S.Bad": "interrupted"}, rows


def test_checker_helpers():
    project = HERE.parent / "formal"
    roots = {"<project>": project.resolve(), "cfsg": (project / ".lake/packages/cfsg").resolve(),
             "TauCeti": (project / ".lake/packages/TauCeti").resolve()}
    opts = checker.package_lean_options(roots["<project>"], "SymmetricSubgroupAsymptotics.Statements")
    assert opts == {"autoImplicit": "false", "relaxedAutoImplicit": "false", "linter.all": "false"}, opts
    assert checker.locate_module("Mathlib.Data.Nat.Basic", roots) is None
    if not roots["cfsg"].is_dir():
        print("  (package part skipped: formal/.lake/packages is not installed)")
        return
    loc = checker.locate_module("TauCeti.Data.Nat.Choose.Cast", roots)
    assert loc and loc[0] == "TauCeti", loc
    opts = checker.package_lean_options(roots["TauCeti"], "TauCeti.Data.Nat.Choose.Cast")
    assert opts.get("warningAsError") == "true" and opts.get("weak.linter.style.longFile") == "1500", opts
    opts = checker.package_lean_options(roots["cfsg"], "CFSG.Certificates.Kernel.Common.Repo")
    assert opts == {"autoImplicit": "false", "relaxedAutoImplicit": "false"}, opts
    loc = checker.locate_module("CFSG.Certificates.Kernel.Common.Repo", roots)
    assert loc and loc[0] == "cfsg"


def test_real_checker_refuses_beside_scheduler():
    # Holds the real build lock briefly (no build is running); the real checker must refuse
    # before taking a lane lock or starting Lean.
    checker.SCHED_LOCK.parent.mkdir(parents=True, exist_ok=True)
    with open(checker.SCHED_LOCK, "a+") as f:
        try:
            fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print("  (skipped: the real scheduler lock is held)")
            return
        r = subprocess.run([sys.executable, "-B", str(HERE / "check_lean.py"),
                            "SymmetricSubgroupAsymptotics/Statements.lean", "--lane", "2",
                            "--project-dir", str(HERE.parent / "formal"), "--log-dir", tempfile.mkdtemp()],
                           capture_output=True, text=True, timeout=60,
                           env={k: v for k, v in os.environ.items() if k != "BUILD_LEAN_TOKEN"})
        assert r.returncode == 2 and "token" in r.stderr, (r.returncode, r.stdout, r.stderr)


if __name__ == "__main__":
    tests = [v for k, v in sorted(globals().items()) if k.startswith("test_")]
    failed = 0
    for t in tests:
        t0 = time.time()
        try:
            t()
            print(f"PASS {t.__name__} ({time.time() - t0:.1f}s)")
        except Exception as exc:
            failed += 1
            print(f"FAIL {t.__name__}: {type(exc).__name__}: {exc}")
    print("all passed" if not failed else f"{failed} failed")
    sys.exit(1 if failed else 0)
