# Manuscript

The manuscript consists of two documents.

* `main.tex`, the paper (about 30 pages). It states the results, explains
  the strategy, proves the count of the critical subgroups, the transfer
  theorems, the section bound for permutation modules, and the final
  induction, and gives the asymptotic evaluation of the main term. For each
  class of orbit actions it states the result and outlines the proof.
* `supplement.tex`, the case analyses, in three parts: orbits that are not
  2-groups, orbits that are 2-groups, and orbits of length three and four.

The two documents share `preamble.tex` and `references.bib`, and refer to
each other through `xr-hyper`: supplement numbers carry the prefix S. The
[reading guide](../docs/blueprint/MANUSCRIPT_ROUTE.md) suggests an order for
reading them, and [SPEC.md](../SPEC.md) states the results precisely.

## Building

With Python 3 and a TeX distribution providing `latexmk`, pdfLaTeX and
BibTeX, run from any directory:

```sh
python3 /path/to/symmetric-subgroup-asymptotics/scripts/build_paper.py
```

This writes `paper/main.pdf` and `paper/supplement.pdf`. Each document is
typeset twice so that the cross-references resolve. Intermediate files go to
a temporary directory; use `--build-dir` to keep them, and `--output` and
`--supplement-output` to choose other output paths. The sources are
copied to the build directory first, so stale auxiliary files in `paper/`
cannot affect the bibliography or cross-references; `--build-dir` must be
outside the repository.

The manuscript is a proof draft. The finite computations it relies on are
described in its Appendix A and in [certificates/](../certificates/README.md).
The theorem has also been proved in Lean, assuming seven published results
that are listed with their sources in
[formal/README.md](../formal/README.md#hypotheses-of-the-final-theorem). The
introduction of the paper and the [top-level README](../README.md#status)
describe what the formal proof covers.
