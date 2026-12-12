# Certificates for the shortened rewrite

These programs implement checks F1, F2, F3, F5 and F6 in
`paper/rewrite/supplement/checks.tex`. Check F4 is
`computations/gap/primitive_rank.py`. Keep generated certificates, logs,
and receipts outside the publication repository. The exception is
`chains/`, whose certificates are the inputs of the F1 and F2 consumers.
No program here invokes
Lean, and passing these checks is not a Lean theorem.

The Python programs use only the standard library. The group producer and
consumer were checked with GAP 4.13.1 and PrimGrp 3.4.4. The certificate
records both versions and the consumer requires a matching environment.

## F1 and F2: chains for normal quotients

The directory `chains/` holds the F1 and F2 consumers and their
certificates. Both consumers use only the Python standard library and do
not call GAP. Run them from the repository root, with Python 3 without
`-O`, and choose an external output location:

```sh
python3 -I computations/shortening/chains/f1/f1_replay.py --verify computations/shortening/chains/f1/full/certificate.json --outdir /external/output/f1
python3 -I computations/shortening/chains/f2/verify_full_f2.py --receipt /external/output/f2_receipt.json
```

- F1: `f1/f1_replay.py` independently verifies all 576 subgroups of an
  explicit Sylow 2-subgroup of S8 and all 470 normal quotients of its 34
  noncritical transitive conjugacy classes, with chain cost at most 6.
  Completeness, conjugacy and the critical exclusion are verified from
  permutations, without a group catalogue. It takes under a second.
- F2: `f2/verify_full_f2.py` scans 28,338 entries in degrees 6, 8, 9, 12,
  16, 18 and 24, selecting 1,136 actions. On each pinned imprimitive
  representative it chooses the lexicographically first minimum-size
  proper nonsingleton block containing the first point. This certifies the selected systems,
  not every block system with a listed local action. Uniform prefix
  certificates cover all normal quotients of 1,129 actions; the other
  seven have all 61 normal quotients checked explicitly. The minimum
  strict chain margin is 1/2, and exactly six quotients use the stated
  cyclic-dual alternatives. It takes about 80 seconds.

F2 retains the pinned TransGrp 3.6.5 classification and representative-index
data as external inputs: `chains/coverage/chunks/` is the exported catalogue,
and `chains/coverage/package_manifest.json` pins the package files. The
consumer independently checks the group, module, terminal-action and
residual normal-lattice witnesses, without accepting GAP or MeatAxe
verdicts. Neither check is a Lean theorem.

### Regenerating the F1 and F2 certificates

The producers are in `chains/` as well. Run them in a scratch copy of
`chains/`, from inside that copy, since they write into it (certificates,
driver files and run receipts under `runs/`). The GAP steps go through
`run_capped.py`, which caps the GAP workspace at 2 GiB, applies a wall
timeout and records a receipt; set `GAP` to the GAP executable. The
certificates were produced with GAP 4.13.1 and TransGrp 3.6.5 from SageMath
10.5.

```sh
cp -R computations/shortening/chains /external/scratch/chains
cd /external/scratch/chains
export GAP=/path/to/gap
# F1, no GAP:
python3 f1/f1_replay.py --produce --outdir f1/full
# F2, the exported catalogue and the selected actions:
python3 run_capped.py --timeout 120 pilot6 coverage/pilot6.g
python3 coverage/export_catalog_chunks.py
python3 coverage/verify_catalog.py coverage/pilot6.jsonl coverage/chunks/*.jsonl \
  --receipt coverage/full_coverage_receipt.json --selected coverage/selected_actions.json
python3 run_capped.py package_path coverage/package_path.g
python3 coverage/pin_package.py --package /path/to/gap/pkg/transgrp \
  --coverage-receipt coverage/full_coverage_receipt.json --output coverage/package_manifest.json
# F2, the chain certificates:
python3 f2/export_prefix_chunks.py
python3 run_capped.py --timeout 120 enhanced f2/enhanced_pilot.g
python3 run_capped.py --timeout 120 residual_pilot f2/residual_pilot.g
python3 run_capped.py --timeout 120 residual_complete f2/residual_complete.g
cp f2/residual_6_9.json f2/residuals/action_6_9.json
```

`f2/enhanced_pilot.g` produced the actual file `f2/enhanced/large.jsonl`,
despite its name. On 12 December 2026 the F1 certificate, the degree-6 and
degree-8 catalogue chunks, the first prefix chunk and the residual
certificate for 6T9 were regenerated this way, and each was identical to
the committed file.

These files were copied on 12 December 2026 from an external bundle,
`directions/finite_conjugacy_certification_20261203`, which keeps the
original run receipts and audits. Three changes were made on copying: the
paths in `chains/coverage/full_coverage_receipt.json` and
`chains/coverage/package_manifest.json` were made relative to `chains/`,
`f2/verify_full_f2.py` now resolves them against that directory, and
`run_capped.py` reads the GAP path from the variable `GAP`. Both
consumers passed from this location.

## Arithmetic checks

From the repository root, choose an existing external output directory:

```sh
python3 -I computations/shortening/affine_arithmetic.py --output /external/output/affine_arithmetic.json
python3 -I computations/shortening/verify_affine_arithmetic.py /external/output/affine_arithmetic.json
python3 -I computations/shortening/block_margins.py --output /external/output/block_margins.json
python3 -I computations/shortening/verify_block_margins.py /external/output/block_margins.json
python3 -I computations/shortening/affine_capacity_arithmetic.py --output /external/output/affine_capacity_arithmetic.json
python3 -I computations/shortening/verify_affine_capacity_arithmetic.py /external/output/affine_capacity_arithmetic.json
```

F5(i) covers all 40 prime powers from 5 through 127. It certifies the exact
GL order factorizations and rational upper bounds for logarithms. Its six
coarse exceptions are 5, 7, 8, 9, 16, and 32, handled separately in the
paper. It does not assert that those six coarse inequalities hold.

F3 covers 45 tail inequalities and 584 finite profile/block-count pairs.
The result is 511 ordinary margins, 63 positive typical margins, and ten
residual profiles. The degree-nine proper-stabilizer argument in the paper
reduces the final profile to the existing F2 entry. The consumer checks
coverage, the numerical module-bound witnesses, and rational margins
without importing the producer or reading provisional group data. The
proof that the nine profiles dominate actual local actions stays in the
paper, as do the infinite divisibility argument and the induced-module
theorem. F1 and F2 use the separate consumers in `chains/`.

F6 covers 62 prime-power degrees below 256 outside the seven local
degrees handled by F3. The exact affine-order bound passes in 60 rows;
7 and 32 are the two coarse exceptions. The minimum positive integer
slack is 861, at degree 27. The consumer also verifies the substituted
degree-32 bound and the base of the dyadic tail. The degree-32 group
bound comes from F5; the degree-seven argument and the induction for
all degrees at least 256 are proved in the paper.

## The 26 small affine groups

Load the producer and explicitly name an external certificate path:

```sh
gap -q -r -m 128m -o 1g -K 2g --quitonbreak -c 'Read("computations/shortening/affine_small.g"); ExportAffineSmall("/external/output/affine_small.g"); QUIT;'
gap -q -r -m 128m -o 1g -K 2g --quitonbreak -c 'Read("computations/shortening/verify_affine_small.g"); VerifyAffineSmall("/external/output/affine_small.g"); QUIT;'
```

Use a wall timeout when orchestrating GAP (120 seconds sufficed for each
check). The `-K` option caps the GAP workspace at 2 GiB; `-o` alone is not
a hard workspace cap.

The producer writes a GAP data record containing literal permutation
generators, a composition series for each point stabilizer, factor orders,
rational logarithm witnesses, and a noncommuting pair for the degree-eight
exception. The separate consumer does not call `CompositionSeries`. It
reconstructs the supplied groups and checks:

- the complete list of affine entries in degrees 8, 16, and 32;
- equality with the pinned library representatives and actual stabilizers;
- series endpoints, strict inclusions, normality, and all orders;
- primality or nonabelian simplicity of every quotient;
- the noncommuting pair, each rational charge, and each strict margin;
- the degree-32 prime-order composition counts, respectively 1, 2, and 0.

The trust boundary includes PrimGrp's completeness and GAP's exact
permutation-group, quotient, and simplicity algorithms. This is a
replayable group certificate, not an independent implementation of GAP or
a formal proof in Lean. The certificate is GAP-readable data; only load
certificates from a trusted source.

The least rational group margin is 173/1750. The full group check takes
under a second on the development machine; no large enumeration is used.
