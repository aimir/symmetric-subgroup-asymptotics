# Transitive 2-groups of degree 8

The check: for every transitive 2-group $U$ of degree 8 other than the
critical action $2^{1+4}_+$, and every normal subgroup $N$ of $U$, the
quotient $U/N$ has a chain of cost at most 6, in the sense of the paper.

`chains.py` enumerates all 576 subgroups of an explicit Sylow 2-subgroup
of $S_8$, and finds a chain for each of the 470 normal quotients of its 34
noncritical transitive conjugacy classes. Sylow conjugacy then gives the
statement for every transitive 2-group of degree 8. Completeness,
conjugacy and the exclusion of the critical action are verified from the
permutations, without GAP or a group catalogue. The program uses only the
Python standard library and takes under a second.

From the repository root, with Python 3 without `-O`:

```sh
# check the committed certificate:
python3 -I computations/degree8_2groups/chains.py --verify computations/degree8_2groups/certificate.json --outdir /external/output
# produce it again:
python3 -I computations/degree8_2groups/chains.py --produce --outdir /external/output
```
