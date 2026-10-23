# Primitive groups and relative ranks

This package contains the finite data for Theorems S3.1, S3.4 and S3.5, Lemma
S3.3 and Theorems S5.2, S6.7 and S9.9, with some supplementary witnesses:
actions, normal subgroups, composition series and maps. The
[format](../../certificates/schema/primitive_rank.md) describes each field and
what the check relies on.

From the repository root, with Python 3 and GAP 4.13.1 with PrimGrp 3.4.4 and
TransGrp 3.6.5:

```sh
python3 computations/gap/primitive_rank.py export --gap-command '/path/to/sage --gap'
python3 computations/gap/primitive_rank.py verify --gap-command '/path/to/sage --gap'
python3 computations/gap/primitive_rank_controls.py --gap-command '/path/to/sage --gap'
```

`--force` overwrites an existing file, and `--data` selects another file. A GAP
executable may be given directly. Producing and checking run in separate
processes. The wrapper rejects GAP errors even when GAP exits with status zero,
and requires the final verdict. The controls change witnesses and check that
the checker rejects them.

| Use | Data |
|---|---|
| Theorem S3.1 | The 7,259 transitive groups of the degrees listed there, and 233 pairs with a transitive normal subgroup in degrees 2, 4 and 8. |
| Relative 3-ranks of transitive groups (Theorems S3.4 and S3.5) | All 20,628 pairs $(U,N)$ in transitive degrees 6, 9, 12 and 18: 20,410 in degrees 6, 12 and 18, and 218 in degree 9. |
| Relative 3-ranks of primitive groups (Lemma S3.3) | 945 pairs for the 253 primitive groups of degree at most 33. |
| Composition factors of order three (Lemma S3.3) | The 336 primitive groups of degree at most 44, and four primitive groups of degree 54. |
| Theorem S9.9 | 91 permutations of order three without fixed points, and the same 521 pairs. |
| Theorem S5.2 | The 116 primitive groups of degrees 5–29 with simple nonabelian socle; the four groups with socle a product of two or more simple groups are treated in the paper. |
| Theorem S6.7 | Thirteen nonsoluble affine groups of degrees 8, 16 and 27, with composition series of their point stabilizers. |
| Supplementary | Witnesses for eleven actions of degree 6 or 12, on which no result of the paper depends; their normal subgroups are among the pairs above. |

The rows overlap, so their counts must not be added as if they were separate
families of subgroups.

The [data](../../certificates/data/primitive_rank.jsonl.gz) contain 7,599
actions and 21,806 normal subgroups, with a header and a footer. A complete check
verifies 908 composition factors with 322,693 assertions, and the controls
reject nine altered inputs. The check relies on the published classifications
and on GAP, as stated in the format description.
