# Small affine primitive actions

The check has two parts.

1. For every prime power $5\leq k=p^d<128$ outside $\{5,7,8,9,16,32\}$,
   an inequality between the weights of the prime factors of
   $|\mathrm{GL}_d(p)|$ and $\bar k/8$ (40 rows).
2. For each of the 26 affine primitive groups of degrees 8, 16 and 32, a
   bound on the weights of the composition factors of a point stabilizer.
   The point stabilizers of the three affine primitive groups of degree 32
   have 1, 2 and 0 composition factors of prime order.

## The arithmetic part

`affine_arithmetic.py` writes the order factorizations and rational upper
bounds for the logarithms, and `verify_affine_arithmetic.py` checks them
independently with integer arithmetic. Both use only the Python standard
library. The smallest margin is 2799/13000.

```sh
python3 -I computations/small_affine_primitive/affine_arithmetic.py --output /external/output/affine_arithmetic.json
python3 -I computations/small_affine_primitive/verify_affine_arithmetic.py /external/output/affine_arithmetic.json
```

## The 26 groups

`affine_small.g` writes a GAP data record with literal permutation
generators, a composition series for each point stabilizer, the factor
orders, rational logarithm witnesses, and a noncommuting pair for the
exception of degree 8. `verify_affine_small.g` reconstructs the groups,
without calling `CompositionSeries`, and checks:

- the complete list of affine entries in degrees 8, 16 and 32;
- equality with the library representatives and their point stabilizers;
- the endpoints, strict inclusions, normality and orders of each series;
- that every quotient has prime order or is nonabelian simple;
- the noncommuting pair, each rational charge and each strict margin;
- the numbers 1, 2 and 0 of prime-order factors in degree 32.

Both run in GAP 4.13.1 with PrimGrp 3.4.4. The data record both versions,
and the checker requires them. The trust boundary includes the
completeness of PrimGrp and GAP's exact algorithms for permutation groups,
quotients and simplicity. The data are GAP code, so only load data from a
trusted source. The smallest margin is 173/1750, and each step takes under
a second; use a wall timeout when orchestrating GAP.

```sh
gap -q -r -m 128m -o 1g -K 2g --quitonbreak -c 'Read("computations/small_affine_primitive/affine_small.g"); ExportAffineSmall("/external/output/affine_small.g"); QUIT;'
gap -q -r -m 128m -o 1g -K 2g --quitonbreak -c 'Read("computations/small_affine_primitive/verify_affine_small.g"); VerifyAffineSmall("/external/output/affine_small.g"); QUIT;'
```

The `-K` option caps the GAP workspace at 2 GiB; `-o` alone is not a hard
cap.
