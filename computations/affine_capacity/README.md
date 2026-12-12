# Affine local actions below degree 256

The check: for every prime power $u=p^d<256$ outside
$\{2,3,4,5,7,8,9,16,32\}$, with $c=\Omega(p^d|\mathrm{GL}_d(p)|)$, where
$\Omega$ counts prime factors with multiplicity,
$54272c+38400\leq25575u$. The same inequality holds for $(u,c)=(32,7)$
and $(256,90)$.

`affine_capacity_arithmetic.py` writes the order factorizations and
integer slacks for the 62 prime powers $u<256$ outside
$\{2,3,4,5,8,9,16\}$, and `verify_affine_capacity_arithmetic.py` checks the
scope, the prime factors, the orders and the slacks independently. Exactly
60 rows pass; the exceptions are 7 and 32, and the smallest positive slack
is 861, at $u=27$. The checker also verifies the two substituted pairs.
Both use only the Python standard library. From the repository root:

```sh
python3 -I computations/affine_capacity/affine_capacity_arithmetic.py --output /external/output/affine_capacity.json
python3 -I computations/affine_capacity/verify_affine_capacity_arithmetic.py /external/output/affine_capacity.json
```

The bound $c\leq7$ for the actual local actions of degree 32 comes from
the check in `small_affine_primitive/`, and the paper proves the
inequality for all degrees at least 256.
