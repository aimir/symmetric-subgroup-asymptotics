# Transitive groups of degree 16 that are not 2-groups

These data are not used by the paper (Theorem S12.14 uses the uniform bound of
Proposition S12.13); they remain as an independent check. From the repository
root:

```sh
python3 computations/gap/run_nonbinary_checks.py --gap-command 'sage --gap'
```

This checks the 527 actions, their normalizers, their 9,249 normal subgroups,
the tuples of irreducible characters, and the quotient maps of types `head`
and `comparator`. It uses only the committed data and GAP's algorithms for
finite groups, makes no library query and does not call `NormalSubgroups`.
The lists of normal subgroups are complete by closure under normal closures of
conjugacy classes; the [format](../../certificates/schema/nonbinary_certificates.md)
gives the argument, the encoding of cyclotomic numbers and the conventions for
maps.

To check also that the data correspond to every group of degree 16 in TransGrp
3.6.5:

```sh
python3 computations/gap/run_nonbinary_checks.py --gap-command 'sage --gap' --catalogue
```

This checks all 1,954 groups, the division into 2-groups and other groups, and
that each group that is not a 2-group is conjugate to an action in the data. It
still relies on the published classification
([LITERATURE.md](../../provenance/LITERATURE.md#classifications-of-small-groups)).

To produce the data again:

```sh
python3 computations/gap/run_nonbinary_checks.py --gap-command 'sage --gap' \
  --produce --data /tmp/nonbinary-regenerated.jsonl.gz
```

The producer starts from the committed actions. It may call `NormalSubgroups`;
it computes the irreducible characters, chooses tuples of least cost, builds
the quotient maps and writes every normal subgroup. The order of characters and
subgroups may differ between versions of GAP, so the checker compares values,
kernels and maps rather than indices. Check new data with `--data` before
using them.

`--actions 16T1071,16T1298` runs a partial check, which never reports a
complete pass. `--timeout` limits the GAP process. Another list of actions given
with `--alphabet` must have the same actions, up to conjugacy, and the same
normalizers. Permutations and indices are checked before GAP runs.

The data check the finite hypotheses of the counting lemmas for characters, for
the map to a comparison group, and for repeated quotients. Those lemmas, the
classification of the transitive groups of degree 16 and GAP's algorithms are
the inputs of this check; it does not verify a recurrence, an attachment, or a
classification in another degree.

## Two blocks of size nine

The same checker has a second scope, also not used by the paper:

```sh
python3 computations/gap/run_nonbinary_checks.py --scope affine9 --gap-command 'sage --gap'
```

It checks 98 actions of degree 18 and 1,823 normal subgroups, all with tuples
of characters satisfying `3^(64*l) * 5^(64*t) <= 2^429`. The actions come from
the construction in [AFFINE9_STRUCTURE.md](AFFINE9_STRUCTURE.md), not from a
library; see the [format](../../certificates/schema/nonbinary_affine9_certificates.md).
To produce the data again, add `--produce --data /tmp/nonbinary-affine9-regenerated.jsonl.gz`.
