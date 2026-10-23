# Six blocks of size two

These data are not used by the paper (Proposition S12.12 uses the uniform bound
of Proposition S12.11); they remain as an independent check. From the
repository root, with Python 3.9 or later and GAP:

```sh
python3 computations/gap/run_six_block.py verify
```

Put `--gap-command 'sage --gap'` before `verify` if GAP comes with Sage. The
default timeout is 7,200 seconds; `--timeout` also goes before the mode. The
[format](../../certificates/schema/six_block.md) gives the scope and both
completeness arguments.

The data contain 56 classes of subgroups of $S_6$, 2,825 subspaces over
$\mathbb F_2$, 112 pairs of a top and an invariant subspace, 224 certificates
for blocks, 182 actions and 2,476 normal subgroups. The checker reconstructs
every conjugating permutation, join, tuple of characters and map onto a model.
It does not call a group library, `NormalSubgroups`, `AllSubgroups`,
`ConjugacyClassesSubgroups` or `ComplementClassesRepresentatives`.

To produce and check new data:

```sh
python3 computations/gap/run_six_block.py export --output candidate_six_block.json.gz
python3 computations/gap/run_six_block.py verify --input candidate_six_block.json.gz
```

The producer may enumerate subgroups and complements. The checker uses explicit
closure witnesses and computes the dimensions of the cocycle spaces from the
relations, so producing data is not a check. An existing output needs
`--force`. Only files in the repository are used.
