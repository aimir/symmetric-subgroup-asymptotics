# Two blocks of size nine: normal subgroups and characters

[`nonbinary_affine9_actions.json`](../data/nonbinary_affine9_actions.json)
lists 98 transitive actions of degree 18, with identifiers `18A1` to `18A98`.
These are construction labels, **not** TransGrp numbers. They are the actions
with a system of two blocks of size nine on which a block stabilizer acts as a
primitive affine group; they are not all transitive groups of degree 18. The
paper does not use these data (Appendix A).

That the list is complete is shown by the separate
[construction](affine9_structure.md): closure of the subgroups of
$\mathrm{GL}_2(3)$, all Goursat graphs, all extensions exchanging the blocks,
and explicit conjugating permutations. The character data below do not infer
completeness from the number 98.

Each action has `construction_index`, its `generators` of degree 18, its
`order`, generators `normalizer_generators` and order `normalizer_order` of its
normalizer in $S_{18}$, and `normal_count`. Every action has family `mixed`.

The stream [`nonbinary_affine9_normals.jsonl.gz`](../data/nonbinary_affine9_normals.jsonl.gz)
has one line for each action, in the same order. Its conjugacy-class
representatives, character values, normal subgroups and joins use the format of
[nonbinary_certificates.md](nonbinary_certificates.md), with permutations of
degree 18. There are 1,823 normal subgroups. Each has a tuple of irreducible
characters whose kernels intersect in exactly that normal subgroup, with $l$
linear characters and $t$ other characters, satisfying

$$3^{64l}5^{64t}\le2^{429},\qquad 429=24\cdot18-3.$$

All tuples in fact have $3^l5^t\le81$. The empty tuple occurs only for the whole
group. The other characters are irreducible, and the designated linear ones are
checked to have degree one. Neither the order of a character table, a label for
an abstract quotient, nor a count of normal subgroups is used as a witness.

As in degree 16, the lists of normal subgroups are complete by closure under
normal closures of conjugacy classes and their joins; `NormalSubgroups` is not
called. Each action keeps its own normalizer, even when two quotients are
isomorphic.

To check the data, from the repository root:

```sh
python3 computations/gap/run_nonbinary_checks.py --scope affine9 --gap-command 'sage --gap'
```

To produce the data again, which may use `NormalSubgroups`:

```sh
python3 computations/gap/run_nonbinary_checks.py --scope affine9 --gap-command 'sage --gap' \
  --produce --data /tmp/nonbinary-affine9-regenerated.jsonl.gz
```

The option `--catalogue` is not available for these actions. The construction
identifies the actions; these data check the hypotheses of the counting lemma
for characters on every quotient.
