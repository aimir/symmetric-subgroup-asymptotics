#!/usr/bin/env python3
"""Build the section-by-section rewrite of the manuscript in paper/rewrite.

The rewrite shares the preamble and bibliography of paper/ and refers to
the current supplement, so the supplement is built first (with
build_paper.py) unless --reference names a directory that already holds
its supplement.aux. TeX intermediates stay in the build directory.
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
        "--reference", type=Path,
        help="Directory with a built supplement.aux (default: build it).",
    )
    args = parser.parse_args()
    latexmk = shutil.which("latexmk")
    if latexmk is None:
        parser.error("latexmk is required; install a local TeX distribution")
    paper = root / "paper"
    rewrite = paper / "rewrite"

    def build(directory: Path) -> None:
        directory.mkdir(parents=True, exist_ok=True)
        reference = args.reference.resolve() if args.reference else directory / "reference"
        if args.reference is None:
            subprocess.run(
                [sys.executable, str(root / "scripts" / "build_paper.py"),
                 "--output", str(reference / "main.pdf"), "--build-dir", str(reference)],
                check=True,
            )
        if not (reference / "supplement.aux").is_file():
            raise RuntimeError(f"no supplement.aux in {reference}")
        out = directory / "rewrite"
        out.mkdir(exist_ok=True)
        env = os.environ.copy()
        # The rewrite's sections come first, so they shadow the old ones.
        env["TEXINPUTS"] = os.pathsep.join(
            (str(rewrite), str(paper), str(reference), os.environ.get("TEXINPUTS", ""))
        )
        env["BIBINPUTS"] = str(paper) + os.pathsep + os.environ.get("BIBINPUTS", "")
        command = [latexmk, "-pdf", "-interaction=nonstopmode", "-halt-on-error",
                   "-file-line-error", f"-outdir={out}", str(rewrite / "main.tex")]
        subprocess.run(command, cwd=out, env=env, check=True)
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
