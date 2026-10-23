# Actions on 12 or 16 blocks of size two

Run these commands from the repository root. The Python programs use only the
standard library. The checks were run with GAP 4.13.1; the optional comparison
with the classifications also needs TransGrp and PrimGrp.

```sh
python3 computations/python/pair_top_modules.py
python3 computations/gap/pair_top_check.py --constructors
python3 computations/python/pair_top_interfaces.py
```

GAP or Sage is found on the search path; a Sage installation can be named with
`--gap-command '/usr/local/bin/sage --gap'`. The wrapper runs it with `-q -T`,
rejects errors and incomplete output, and stops the process group on timeout
(`--timeout`, in seconds); a timeout counts as a failure.

All three commands are needed. The Python program for modules constructs every
invariant subspace and the equations for homomorphisms from the actions. The GAP
program constructs every normal subgroup as an intersection of kernels of
irreducible characters and checks the tuple of characters for it. With
`--constructors` it also rebuilds the 24, 29 and 15 imprimitive tops and checks
the 68 conjugating permutations. The program for interfaces checks that these
records refer to the same actions, checks the averaging maps and the maps on
blocks, and evaluates the inequalities for degree 24 or 32. See the
[format](../../certificates/schema/pair_top_certificates.md).

Expected totals for the modules:

| Family | Tops | Invariant subspaces | Simple quotients | Hom entries |
|---|---:|---:|---:|---:|
| Degree 12 | 301 | 5,044 | 8,483 | 10,960 |
| Eight blocks of size four | 24 | 170 | 169 | 361 |
| Four blocks of size four, no 3-part in the kernel | 29 | 812 | 1,659 | 1,624 |
| Two affine blocks of size eight | 15 | 140 | 146 | 399 |
| Primitive affine of degree 16 | 20 | 198 | 233 | 680 |
| Six blocks of size two | 2 | 12 | 14 | 24 |

The group check covers all 4,623 normal subgroups: 3,914, 147, 349, 95, 101 and
17 in these families. The check for eight blocks of size four also verifies
4,479 triples of the inequality for products. The totals are regression checks;
completeness comes from the constructions by vectors and by kernels of
characters.

To produce the data again from the committed list of tops:

```sh
python3 computations/python/pair_top_modules.py --produce
python3 computations/gap/pair_top_check.py --constructors --produce
```

The producers overwrite only their own output; `--data` writes elsewhere, and
`--construction-data` selects the file of conjugating permutations. The option
`--classifiers` compares the tops of degree 12 and the primitive tops of
degrees 8 and 16 with GAP's libraries; the default check needs no library. The
role of the classifications, of the reductions to these block structures and
of the general lemmas for normal subgroups is stated in the format description.

All files contain explicit data and no files from outside the repository.
Normal subgroups with isomorphic quotients are kept separate, and the degree
of a top never replaces the degree or the weight of the action.
