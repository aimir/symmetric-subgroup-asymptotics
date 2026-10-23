# Two blocks of size nine

This package constructs all transitive groups of degree 18 with two blocks of
size nine on which a block stabilizer acts as a primitive affine group, and
identifies them with the 98 actions used by the data for their normal
subgroups and characters. The paper does not use these data (Appendix A). The
[format](../../certificates/schema/affine9_structure.md) states the
completeness argument, the witnesses and what the check relies on.

From the repository root, with Python 3 and GAP 4.13.1:

```sh
python3 computations/gap/affine9_structure.py export --gap-command '/path/to/sage --gap'
python3 computations/gap/affine9_structure.py verify --gap-command '/path/to/sage --gap'
python3 computations/gap/affine9_structure_controls.py --gap-command '/path/to/sage --gap'
```

A GAP executable may be given directly. `--force` replaces an existing output,
`--data` selects another file and `--alphabet` another list of actions.
Producing and checking run in separate GAP processes. The wrapper parses JSON
as data, rejects GAP errors even when GAP exits with status zero, and requires
the complete verdict. All inputs are in the repository.

| Step | Witnesses |
|---|---|
| Subgroups of $\mathrm{GL}_2(3)$ | 16 representatives and 768 adjoining edges with conjugating elements. |
| Primitive affine actions on a block | Seven irreducible stabilizers, with all normal subgroups of the affine group. |
| Goursat graphs | 75 representatives of cosets of inner automorphisms with inner square; seven have order greater than two. |
| Extensions | All 141 involutions outside the base and their preimages, reduced to 116 certificates by conjugation in the wreath product. |
| Nonsplit extensions | 36 certificates with no involution outside the kernel on the blocks. |
| Actions | Conjugating permutations in $S_{18}$ to all 98 pairwise nonconjugate targets. |

The [data](../../certificates/data/affine9_structure.json.gz) are one compressed
JSON object of 7,395 bytes. A complete check passes 5,179 assertions. Eight
controls remove or change adjoining edges, irreducibility, normal subgroups,
cosets, involutions, the nonsplit flags, targets or orders of automorphisms;
all are rejected.

The 116 certificates overlap on the 98 targets and are not separate cases. The
lists of normal subgroups of the actions on a block use `NormalSubgroups`; no
library of groups is used. The data for normal subgroups and characters check
all normal subgroups of the 98 actions after this identification.
