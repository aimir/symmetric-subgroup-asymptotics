#!/usr/bin/env python3
"""Build the section-by-section rewrite of the manuscript in paper/rewrite.

The rewrite shares the preamble and bibliography of paper/. Its rebuilt
supplement, paper/rewrite/supplement.tex, refers to the current paper, so
the current paper is built first (with build_paper.py) unless --reference
names a directory that already holds its main.aux and supplement.aux. The
rebuilt supplement is built next, against the current paper's labels, and
then the rewrite, which refers to the rebuilt supplement. The supplement
also refers to the rewrite, so it is built once more at the end. TeX
intermediates stay in the build directory.
"""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def main() -> None:
    root = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="PDF of the rewrite.")
    parser.add_argument("--build-dir", type=Path, help="Keep intermediates here.")
    parser.add_argument(
        "--supplement-output", type=Path,
        help="Also copy the PDF of the rebuilt supplement here.",
    )
    parser.add_argument(
        "--reference", type=Path,
        help="Directory with a built main.aux and supplement.aux (default: build them).",
    )
    args = parser.parse_args()
    latexmk = shutil.which("latexmk")
    if latexmk is None:
        parser.error("latexmk is required; install a local TeX distribution")
    paper = root / "paper"

    def build(directory: Path) -> None:
        directory.mkdir(parents=True, exist_ok=True)
        reference = args.reference.resolve() if args.reference else directory / "reference"
        if args.reference is None:
            subprocess.run(
                [sys.executable, str(root / "scripts" / "build_paper.py"),
                 "--output", str(reference / "main.pdf"), "--build-dir", str(reference)],
                check=True,
            )
        for name in ("main.aux", "supplement.aux"):
            if not (reference / name).is_file():
                raise RuntimeError(f"no {name} in {reference}")
        out = directory / "rewrite"
        out.mkdir(exist_ok=True)
        # The rebuilt supplement refers to the current paper as currentmain.
        shutil.copy2(reference / "main.aux", out / "currentmain.aux")
        sources = directory / "sources"
        shutil.copytree(
            paper, sources, dirs_exist_ok=True,
            ignore=shutil.ignore_patterns(
                "main.pdf", "supplement.pdf", "*.aux", "*.bbl", "*.blg", "*.log",
                "*.out", "*.toc", "*.fls", "*.fdb_latexmk", "*.synctex.gz",
            ),
        )
        env = os.environ.copy()
        # Use fresh bibliographies and local cross-references. The reference
        # build's .bbl files must not hide newly cited entries in the rewrite.
        # The rewrite's sections precede the old ones in the isolated sources.
        env["TEXINPUTS"] = os.pathsep.join(
            (str(out), str(sources / "rewrite"), str(sources),
             os.environ.get("TEXINPUTS", ""))
        )
        env["BIBINPUTS"] = str(sources) + os.pathsep + os.environ.get("BIBINPUTS", "")
        def latex(source: Path) -> None:
            command = [latexmk, "-pdf", "-interaction=nonstopmode", "-halt-on-error",
                       "-file-line-error", f"-outdir={out}", str(source)]
            subprocess.run(command, cwd=out, env=env, check=True)

        # The supplement first, so that the rewrite finds its supplement.aux
        # in the output directory before the old one in the reference.
        latex(sources / "rewrite" / "supplement.tex")
        latex(sources / "rewrite" / "main.tex")
        # The supplement's references to the rewrite need the rewrite's main.aux.
        latex(sources / "rewrite" / "supplement.tex")
        if args.supplement_output is not None:
            args.supplement_output.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(out / "supplement.pdf", args.supplement_output)
            print(f"Rebuilt supplement: {args.supplement_output.resolve()}")
        result = out / "main.pdf"
        if not result.is_file():
            raise RuntimeError("TeX completed without producing main.pdf")
        args.output.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(result, args.output)
        print(f"Rewrite: {args.output.resolve()}")

    if args.build_dir is not None:
        build(args.build_dir.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="paper-rewrite-") as temporary:
            build(Path(temporary))


if __name__ == "__main__":
    main()
