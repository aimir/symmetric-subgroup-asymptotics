# Historical provisional checks

These earlier programs are retained for comparison. The F1 and F2 scripts
trust GAP's library functions and the MeatAxe, use floating-point weights,
and print verdicts; they are no longer the evidence used in the rebuilt
supplement. Completed exact certificates and separate consumers now cover
F1 and F2, with F2 restricted to the selected minimum-block systems described
in its statement. Their replay instructions, scope and catalogue dependence,
along with the current F3, F5 and F6 checks, are documented in
[`computations/README.md`](../../README.md#finite-checks-of-the-rewritten-paper).

The former F3 program `exceptions.py` and its chief-factor data are also
retained for comparison, but are no longer inputs to the rewritten F3.
None of these historical programs establishes a Lean theorem.

The historical commands below run from the repository root. GAP 4.13.1 was
tested, also as
`sage --gap`.

| Program | Statement | What it prints |
|---|---|---|
| `degree8.g` | F1: every quotient of every transitive 2-group of degree 8 other than 8T22 has a chain of cost at most 6 | the least margin for each group, then `F1 PASS` |
| `small_blocks.g` | F2: the actions with small blocks of degree at most 24 left over by the exception table | one line for each quotient that needs the lemma on cyclic duals, then `F2 PASS` |
| `exceptions.py` | Former F3: positive typical margins on the exceptional block counts of degree above 24 (exact arithmetic) | the nonpositive entries, which must all have degree at most 24, then `F3 PASS`; `--table` prints all margins |
| `chief_factors.g` | producer of `chief_factors.txt`, the chief factors of the primitive affine groups of degrees 2, 3, 4, 5, 8, 9 and 16 | the data file |
| `class_two_split.g` | cross-check of the proposition that subgroups in class 2 split; not used by any proof | non-split counts, which must be 0, and two controls, which must be positive |
| `typical.g` | the library used by the GAP programs | |

Commands:

```sh
gap -q computations/gap/provisional/degree8.g
gap -q computations/gap/provisional/small_blocks.g
python3 -I computations/gap/provisional/exceptions.py
gap -q computations/gap/provisional/chief_factors.g | diff - computations/gap/provisional/chief_factors.txt
gap -q computations/gap/provisional/class_two_split.g
```

`degree8.g` takes about a second, `small_blocks.g` up to an hour (it
scans the transitive groups of degree 24 and checks 1,136 actions), and the
others seconds.

The chain cost is defined in `typical.g`: for a normal subgroup N of a
transitive group U of degree k, the least value of v + Σ w(p)·μ over chains of
normal subgroups of U from N to some M with elementary abelian factors, where
μ is the largest value of dim Hom(X, layer)/dim X over simple modules X,
w(2) = 2, w(3) = 3 and w(p) = 8 log₂(p)/p for p ≥ 5 (in units of r/8), and v
is the number of blocks of a block system whose kernel lies in M, or the least
degree of a faithful permutation representation of U/M. The criterion holds
when the cost is less than k − (k mod 2).
