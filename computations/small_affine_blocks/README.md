# Small affine blocks

The check: the finite arithmetic for blocks whose local actions are small
affine groups. For each of the nine block profiles of the paper and each
column of its table of tails, one inequality holds (45 cases). For the 65
divisors $\ell\geq2$ of 46080 and each profile (584 pairs), either the
ordinary margin is at least $u\ell/4096$ (511 pairs), or the margin with
the smaller weights is positive (63 pairs), or the pair is one of ten
listed residual profiles, which the paper treats separately.

`block_margins.py` writes the certificates, and `verify_block_margins.py`
checks their coverage, the module-bound witnesses and the rational margins
independently, without importing the producer. Both use only the Python
standard library and exact rational arithmetic, with no group-library data.
From the repository root:

```sh
python3 -I computations/small_affine_blocks/block_margins.py --output /external/output/block_margins.json
python3 -I computations/small_affine_blocks/verify_block_margins.py /external/output/block_margins.json
```

The proof that the nine profiles dominate the actual local actions, the
infinite divisibility argument and the induced-module theorem are in the
paper.
