"""Write the compile graph of the Lean proof for scripts/build_lean.py (read only).

usage: python3 -B scripts/plan_lean.py <project> <out.json> [--root M]... [--package P]...
           [--history times.json]

Nodes are the modules that the roots import, directly or not, whose sources are in the
project or in a compiled package (default: cfsg, TauCeti). The default roots are
`SymmetricSubgroupAsymptotics` (the proof from the classification),
`Checks.Erdos1162Audit` and `Checks.Erdos1162UnconditionalChallengeAudit`; the
unconditional theorem is left out, since it imports all of AxiomMath's proof. Imports
are read with the checker's own header parser (scripts/check_lean.py), so the graph
matches what each check validates. Every other import must already have an object
(Mathlib and its dependencies come from Mathlib's cache, Init/Lean/Std/Lake from the
toolchain); missing ones are listed.

Each node carries an expected compile time and peak memory from earlier receipts
(`--history`, module -> [seconds, peak MiB]); modules without history get the median of
their package. The scheduler uses them to start the longest chains first.
"""
import argparse
import importlib.util
import json
import statistics
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("check_lean", HERE / "check_lean.py")
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)

CORE = {"Init", "Lean", "Std", "Lake"}


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("project", type=Path, help="the Lake project, normally formal/")
    ap.add_argument("out", type=Path, help="where to write the graph (JSON)")
    ap.add_argument("--root", action="append", default=[])
    ap.add_argument("--package", action="append", default=[])
    ap.add_argument("--history", type=Path, help="JSON: module -> [seconds, peak MiB]")
    args = ap.parse_args(argv)
    project, out = args.project.resolve(), args.out
    roots = args.root or ["SymmetricSubgroupAsymptotics", "Checks.Erdos1162Audit",
                          "Checks.Erdos1162UnconditionalChallengeAudit"]
    packages = args.package or ["cfsg", "TauCeti"]
    history = json.loads(args.history.read_text()) if args.history else {}

    package_roots = {"<project>": project}
    for p in packages:
        package_roots[p] = (project / ".lake/packages" / p).resolve()
    external_libs = [d / ".lake/build/lib/lean" for d in sorted((project / ".lake/packages").iterdir())
                     if d.name not in packages]

    nodes, missing, stack = {}, {}, list(roots)
    seen = set()
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        located = checker.locate_module(m, package_roots)
        if located is None:
            if m.split(".")[0] in CORE:
                continue
            rel = Path(m.replace(".", "/")).with_suffix(".olean")
            if not any((lib / rel).is_file() for lib in external_libs):
                missing.setdefault(m, [])
            continue
        name, _, source = located
        imports = checker.direct_imports(source)
        nodes[m] = {"src": str(source.relative_to(project)), "pkg": name, "all_imports": imports}
        stack.extend(imports)
    for m, n in nodes.items():
        n["imports"] = sorted({i for i in n.pop("all_imports") if i in nodes})
    # who imports a missing external
    for m, n in nodes.items():
        for i in checker.direct_imports(project / n["src"]):
            if i in missing and len(missing[i]) < 3:
                missing[i].append(m)

    by_pkg = {}
    for m, n in nodes.items():
        if m in history:
            by_pkg.setdefault(n["pkg"], []).append(history[m])
    med = {p: (statistics.median(v[0] for v in vs), statistics.median(v[1] for v in vs))
           for p, vs in by_pkg.items()}
    for m, n in nodes.items():
        if m in history:
            n["est_s"], n["est_mib"], n["hist"] = history[m][0], history[m][1], True
        else:
            n["est_s"], n["est_mib"] = med.get(n["pkg"], (10.0, 2000.0))
            n["hist"] = False

    counts = {}
    for n in nodes.values():
        counts[n["pkg"]] = counts.get(n["pkg"], 0) + 1
    result = {"project": str(project), "packages": packages, "roots": roots, "nodes": nodes, "missing_external": missing}
    out.write_text(json.dumps(result))
    print("nodes by package:", counts)
    print("with history:", sum(n["hist"] for n in nodes.values()),
          "| expected hours:", round(sum(n["est_s"] for n in nodes.values()) / 3600, 1))
    print("missing external objects:", len(missing), list(missing.items())[:5])


if __name__ == "__main__":
    main(sys.argv[1:])
