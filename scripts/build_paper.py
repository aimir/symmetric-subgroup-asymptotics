#!/usr/bin/env python3
"""Build the manuscript and its supplement, keeping TeX intermediates outside the tree.

The two documents cross-reference each other through xr-hyper, so each is
typeset once, then both are typeset again with the other's labels available.
"""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def main() -> None:
    root = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=root / "paper" / "main.pdf")
    parser.add_argument(
        "--supplement-output", type=Path, default=None,
        help="Supplement PDF (default: supplement.pdf next to --output).",
    )
    parser.add_argument(
        "--build-dir", type=Path,
        help="Keep intermediates in this directory (default: a temporary directory).",
    )
    args = parser.parse_args()
    latexmk = shutil.which("latexmk")
    if latexmk is None:
        parser.error("latexmk is required; install a local TeX distribution")
    paper = root / "paper"
    env = os.environ.copy()
    for variable in ("TEXINPUTS", "BIBINPUTS"):
        env[variable] = str(paper) + os.pathsep + env.get(variable, "")

    supplement_output = args.supplement_output or args.output.with_name("supplement.pdf")

    def build(directory: Path) -> None:
        directory.mkdir(parents=True, exist_ok=True)
        sources = directory / "sources"
        shutil.copytree(
            paper, sources, dirs_exist_ok=True,
            ignore=shutil.ignore_patterns(
                "main.pdf", "supplement.pdf", "*.aux", "*.bbl", "*.blg", "*.log",
                "*.out", "*.toc", "*.fls", "*.fdb_latexmk", "*.synctex.gz",
            ),
        )
        for document in ("main", "supplement"):
            source = directory / f"{document}.tex"
            if source.resolve() != (paper / f"{document}.tex").resolve():
                shutil.copy2(paper / f"{document}.tex", source)
        build_env = env.copy()
        # Stale auxiliaries beside the original sources must not shadow
        # the bibliography and references generated in this build directory.
        # xr-hyper reads the other document's .aux file from the build directory.
        build_env["TEXINPUTS"] = os.pathsep.join(
            (str(directory), str(sources), os.environ.get("TEXINPUTS", ""))
        )
        build_env["BIBINPUTS"] = str(sources) + os.pathsep + os.environ.get("BIBINPUTS", "")
        for force in (False, True):
            for document in ("supplement", "main"):
                command = [latexmk, "-pdf", "-interaction=nonstopmode", "-halt-on-error",
                           "-file-line-error", f"-outdir={directory}", f"{document}.tex"]
                if force:
                    command.insert(1, "-g")
                subprocess.run(command, cwd=directory, env=build_env, check=True)
        for document, output in (("main", args.output), ("supplement", supplement_output)):
            result = directory / f"{document}.pdf"
            if not result.is_file():
                raise RuntimeError(f"TeX completed without producing {document}.pdf")
            output.parent.mkdir(parents=True, exist_ok=True)
            if result.resolve() != output.resolve():
                shutil.copy2(result, output)
            print(f"{document.capitalize()}: {output.resolve()}")

    if args.build_dir is not None:
        directory = args.build_dir.resolve()
        if directory.is_relative_to(root):
            parser.error("--build-dir must be outside the publication repository")
        build(directory)
    else:
        with tempfile.TemporaryDirectory(prefix="symmetric-subgroups-tex-") as tmp:
            build(Path(tmp))


if __name__ == "__main__":
    main()
