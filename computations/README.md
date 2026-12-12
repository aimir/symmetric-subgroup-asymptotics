# Computations

These programs check the finite data of Appendix A of the paper, and produce
the certificates that the Lean proof checks. A program that accepts some data
shows only that the data pass its checks; what this does and does not prove is
discussed in [ASSUMPTIONS.md](../ASSUMPTIONS.md#finite-computations) and
[FINITE_CERTIFICATES.md](../docs/blueprint/FINITE_CERTIFICATES.md). The
programs read only files in this repository. There is no continuous
integration.

All commands are run from the repository root. GAP 4.13.1 has been tested; the
GAP wrappers find `gap` or `sage --gap` on the search path, accept
`--gap-command` to choose another executable without a shell, and reject GAP
errors and missing verdicts even when GAP exits with status zero. All Python
checks exit with a nonzero status when they reject their input. Some complete
checks take several minutes.

## The finite checks F1–F6

These are the finite checks cited in the rewritten paper
(`paper/rewrite/supplement/checks.tex`). Each one has a producer and a
separate consumer. Check F4 is `computations/gap/primitive_rank.py`,
described in [PRIMITIVE_RANK.md](gap/PRIMITIVE_RANK.md). The F1 and F2
certificates are committed in `computations/chains/`. The others take
seconds to produce, so write them to a directory outside the repository.
No program here invokes Lean, and passing these checks is not a Lean
theorem.

### F1 and F2: chains for normal quotients

Both consumers use only the Python standard library and do not call GAP.
Run them with Python 3 without `-O`:

```sh
python3 -I computations/chains/f1/f1_replay.py --verify computations/chains/f1/full/certificate.json --outdir /external/output/f1
python3 -I computations/chains/f2/verify_full_f2.py --receipt /external/output/f2_receipt.json
```

- F1: `f1/f1_replay.py` independently verifies all 576 subgroups of an
  explicit Sylow 2-subgroup of S8 and all 470 normal quotients of its 34
  noncritical transitive conjugacy classes, with chain cost at most 6.
  Completeness, conjugacy and the critical exclusion are verified from
  permutations, without a group catalogue. It takes under a second.
- F2: `f2/verify_full_f2.py` scans 28,338 entries in degrees 6, 8, 9, 12,
  16, 18 and 24, selecting 1,136 actions. On each pinned imprimitive
  representative it chooses the lexicographically first minimum-size
  proper nonsingleton block containing the first point. This certifies
  the selected systems, not every block system with a listed local action.
  Uniform prefix certificates cover all normal quotients of 1,129 actions;
  the other seven have all 61 normal quotients checked explicitly. The
  minimum strict chain margin is 1/2, and exactly six quotients use the
  stated cyclic-dual alternatives. It takes about 80 seconds.

F2 takes the pinned TransGrp 3.6.5 classification and representative-index
data as external inputs: `chains/coverage/chunks/` is the exported
catalogue, and `chains/coverage/package_manifest.json` pins the package
files. The consumer independently checks the group, module,
terminal-action and residual normal-lattice witnesses, without accepting
GAP or MeatAxe verdicts.

To regenerate the certificates, run the producers in a copy of `chains/`,
from inside that copy, since they write into it (certificates, driver files
and run receipts under `runs/`). The GAP steps go through `run_capped.py`,
which caps the GAP workspace at 2 GiB, applies a wall timeout and records a
receipt; set `GAP` to the GAP executable. The certificates were produced
with GAP 4.13.1 and TransGrp 3.6.5.

```sh
cp -R computations/chains /external/scratch/chains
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

`f2/enhanced_pilot.g` writes `f2/enhanced/large.jsonl`.

### F3, F5(i) and F6: arithmetic

These programs use only the Python standard library:

```sh
python3 -I computations/block_margins.py --output /external/output/block_margins.json
python3 -I computations/verify_block_margins.py /external/output/block_margins.json
python3 -I computations/affine_arithmetic.py --output /external/output/affine_arithmetic.json
python3 -I computations/verify_affine_arithmetic.py /external/output/affine_arithmetic.json
python3 -I computations/affine_capacity_arithmetic.py --output /external/output/affine_capacity_arithmetic.json
python3 -I computations/verify_affine_capacity_arithmetic.py /external/output/affine_capacity_arithmetic.json
```

F3 covers 45 tail inequalities and 584 finite profile/block-count pairs.
The result is 511 ordinary margins, 63 positive typical margins, and ten
residual profiles. The degree-nine proper-stabilizer argument in the paper
reduces the final profile to the existing F2 entry. The consumer checks
coverage, the numerical module-bound witnesses, and rational margins
without importing the producer or reading provisional group data. The
proof that the nine profiles dominate actual local actions stays in the
paper, as do the infinite divisibility argument and the induced-module
theorem.

F5(i) covers all 40 prime powers from 5 through 127. It certifies the exact
GL order factorizations and rational upper bounds for logarithms. Its six
coarse exceptions are 5, 7, 8, 9, 16, and 32, handled separately in the
paper. It does not assert that those six coarse inequalities hold.

F6 covers 62 prime-power degrees below 256 outside the seven local
degrees handled by F3. The exact affine-order bound passes in 60 rows;
7 and 32 are the two coarse exceptions. The minimum positive integer
slack is 861, at degree 27. The consumer also verifies the substituted
degree-32 bound and the base of the dyadic tail. The degree-32 group
bound comes from F5; the degree-seven argument and the induction for
all degrees at least 256 are proved in the paper.

### F5(ii): the 26 small affine groups

The producer and consumer run in GAP 4.13.1 with PrimGrp 3.4.4. The
certificate records both versions, and the consumer requires a matching
environment. Name an external certificate path:

```sh
gap -q -r -m 128m -o 1g -K 2g --quitonbreak -c 'Read("computations/affine_small.g"); ExportAffineSmall("/external/output/affine_small.g"); QUIT;'
gap -q -r -m 128m -o 1g -K 2g --quitonbreak -c 'Read("computations/verify_affine_small.g"); VerifyAffineSmall("/external/output/affine_small.g"); QUIT;'
```

Use a wall timeout when orchestrating GAP (120 seconds suffices for each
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
certificates from a trusted source. The least rational group margin is
173/1750, and the check takes under a second.

## Checks with the Python standard library

With Python 3.9 or later:

```sh
python3 computations/python/verify_degree16_quotient.py
python3 computations/python/verify_simultaneous_transport.py
python3 computations/python/critical_coefficients.py --check --max-degree 24
```

These three programs use only the standard library and work from any directory.
The first reads the committed JSON file by default and accepts another path;
the second builds its finite inputs itself.

| Program | What it checks, and what it does not |
|---|---|
| `verify_degree16_quotient.py` | The map of degree 16 in case (iv) of Lemma S18.7 is onto, with the stated kernel, subdirect image and invariants. It does not identify library labels or check a complete list. |
| `verify_simultaneous_transport.py` | 979 finite assertions, including the multiplication of the actions: 36 reconstructions with three coordinates (Section S19) preserve one joint quotient and keep an orbit with action $C_4$. It does not check the bound for the cost of the reconstruction in the asymptotic count. |
| `critical_coefficients.py --check` | The recurrence for the coefficients $c_m$ agrees with the separate sum over orbit types up to rank 20, and the recurrence for $G_m$ with the product formula. It prints a CSV table of $L_n$, not of the actual numbers $s_n$. |

## Transitive 2-groups of degree at most 16

```sh
python3 computations/gap/finite_menu.py verify
```

This checks every transitive 2-group of degree 2, 4, 8 and 16, every normal
subgroup of the actions outside the list $\mathcal A$, the certificates of
Lemma S18.7 and all normalizers. The list of actions is complete by closure
under transitive subgroups of index two, starting from a Sylow subgroup, and
the lists of normal subgroups by closure under central extensions of order two.
The checker uses no library and does not call `NormalSubgroups`. See
[FINITE_MENU.md](gap/FINITE_MENU.md) for producing data and for controls.

## The exceptional actions

```sh
python3 computations/python/verify_carrier_transitions.py
python3 computations/gap/run_carrier_checks.py
```

These check the 14,008 normal subgroups of the masters of Section S20 with
their rows and the completeness of the lists, the seven maps from masters, the
reduction of Section S21 and the two rational certificates for the quadratic
inequality ([CARRIER_CHECKS.md](gap/CARRIER_CHECKS.md)). The group checks and
the rational checks verify different hypotheses of the joint count; both are
needed.

Small certificates for the five masters of degree 16, for the Lean proof, can be
produced one at a time:

```sh
python3 -B computations/python/export_lean_derived_square_words.py --master 1082 --check
```

The other masters are `1083`, `1084`, `1332` and `1547`. The program checks
the permutations, their inverses and the order of the generators, then searches
for words under fixed limits on states, operations and time. With `--check` it
compares the Lean source with the committed one without writing files; with
`--write` it writes that one source. Optional `--report` output must go outside
the repository. The program never runs Lean and does not prove completeness of
any list; Lean checks each equation of words and derives the identity for the
kernel of the evaluation map on the group itself.

The same five masters have certificates for their derived subgroups and
centralizers:

```sh
python3 -B computations/python/export_lean_derived_group_words.py --master 1082 --check
python3 -B computations/python/export_lean_carrier_rank.py --master 1082 --check
```

These list at most 64 elements of the derived subgroup, under fixed limits on
operations and time, using words in the generators, checked transitions and
conjugation by the whole group. The second program also checks the exact bytes
of the first one's output. Its rows cover every element of the derived subgroup
commuting with one element of the group, so a general theorem on centralizers
bounds the relative ranks of all normal subgroups contained in the derived
subgroup. No list of normal subgroups and no table of the whole group is
produced. Lean checks the output separately; the decision proofs for 64 rows are
split into separate declarations to limit the resources used.

## Other finite data

```sh
python3 computations/gap/run_nonbinary_checks.py --catalogue
python3 computations/gap/primitive_rank.py verify
python3 computations/gap/pair_top_check.py --classifiers --constructors
python3 computations/python/pair_top_modules.py
python3 computations/python/pair_top_interfaces.py
python3 computations/gap/run_six_block.py verify
python3 computations/gap/run_four_block.py verify
python3 computations/gap/affine9_structure.py verify
python3 computations/gap/run_nonbinary_checks.py --scope affine9
python3 computations/gap/run_carrier_socket.py
python3 computations/python/verify_critical_quadratic.py
```

The [certificate inventory](../certificates/README.md) describes each dataset
and its schema, and says which of them the paper uses. The checks verify the
completeness of the lists of normal subgroups and modules, the maps, and the
normalizers that give the weights. The libraries of primitive and transitive
groups are fixed versions, as documented. The option `--catalogue` of the
first command and `--classifiers` of the third check that the data correspond
to these libraries; they use the classifications, they do not prove them. The
option `--constructors` rebuilds the 24, 29 and 15 imprimitive tops of
Section S11 and checks their conjugating permutations.

## The four maps of case (iv) and a moment test

```sh
python3 computations/gap/run_local_checks.py
```

This checks the four maps of case (iv) of Lemma S18.7 with 454 assertions, and a
test of the moment count for orbits with action $C_3$ with 894 assertions. The
default run uses only permutations and no library labels. The optional check of
labels and the producer for the data of degree 8 are described in the
[GAP instructions](gap/README.md). Checking that each certificate is correct and
checking that a list is complete are different tasks, as explained in
[FINITE_CERTIFICATES.md](../docs/blueprint/FINITE_CERTIFICATES.md).

## Certificates for the Lean proof

The remaining programs produce Lean source files, which are then checked by the
Lean kernel. Their output is not trusted: a certificate is accepted only when
the Lean check succeeds. Check Lean modules one at a time, in order of their
imports, with the [resource-limited runner](../scripts/check_lean.py), as in
[formal/README.md](../formal/README.md#checking-the-proof). Generated modules
are ignored by git, logs and check records belong outside the repository, and
the old programs that built complete action tables and all lifts of normal
subgroups in parallel are disabled.

### The four maps

```sh
python3 computations/python/export_lean_carriers.py
python3 computations/python/export_lean_carriers.py --check
python3 computations/python/export_lean_carriers.py --chart 16T1086 --modular
python3 computations/python/export_lean_carriers.py --chart 16T1086 --modular --check
```

The program reads the committed data for 2-groups and writes the four maps of
case (iv) and the words describing the orbits of $P$. It uses only the standard
library and finds its input relative to its own location. With `--check` it
compares its output with the committed files. The map of degree 16 always
consists of the modules in `GeneratedCarrier16T1086/` and the wrapper
`BinaryExceptional16T1086.lean`; `--modular` is still accepted with
`--chart 16T1086`. Choosing that map leaves the other three and the files for
the orbits unchanged.

Each table has at most 1024 rows. For degree 16 the graph of $\alpha$ has
exactly 1024 rows, the graph of $\beta$ and the quotient 256, the normal
subgroup four and the kernel of $\beta$ one. Each map of degree 8 has at most 64
rows. The default run requires exactly these four maps. It reconstructs their
generator transitions and words without rebuilding the action tables or the
lifts of normal subgroups.

Check the Lean modules in this order:

1. `FiniteGroupCertificates.lean`, then, for each of the families `Alpha`,
   `Beta`, `Quotient`, `Axis` and `CoverKernel` of degree 16, its modules,
   `Data`, all `RowsNNN` modules, and `Certificate`.
2. `AlphaMapsData` and `BetaMapsData`, their `CheckNNN` modules for images and
   kernels, `AlphaIdentification` and `BetaIdentification`, and the wrapper
   `BinaryExceptional16T1086.lean`.
3. The three maps `BinaryExceptional8T16/8T20/8T21.lean`,
   `BinaryPermutationBlocks.lean` and `BinaryCheckedTransport.lean`.
4. `BinaryExceptionalBlocks.lean`, `BinaryExceptional16Proper.lean` and
   `BinaryExceptionalCarriers.lean`.

For example, after the modules it imports have been checked:

```sh
python3 -B scripts/check_lean.py SymmetricSubgroupAsymptotics/BinaryExceptionalCarriers.lean --log-dir ../lean-check-logs
```

The permutations, inverse rows, Cayley transitions and words are untrusted
data. Lean checks their equations and proves the images of the maps, both
kernels, the reconstruction with an arbitrary additional factor, and the
projections onto the orbits. Lookups in balanced trees and proofs split into
pieces limit repeated reduction in the kernel; no native evaluation and no
external verdict is used. These four maps do not show that the list of 2-groups
is complete.

### Sylow subgroups and certificates for actions

```sh
python3 computations/python/export_lean_wreath_roots.py --check
python3 computations/python/export_lean_menu_cayley.py --check
python3 computations/python/export_lean_action_registry.py --width 8 --check
python3 computations/python/export_lean_generator_edges.py --check
```

The first program writes short words, in both directions, between the
generators of the iterated wreath products of degrees 2, 4, 8 and 16 and the
roots of the list of 2-groups; Lean proves that they are Sylow subgroups from a
faithful action of the iterated wreath product and its order. The second writes
numeric codes of permutations, generator transitions and paths to a parent;
these give finite groups that Lean can compute with and identify with the
permutation groups, without using a declared order or a Python result. By
default it covers the actions of degrees 2 and 4 and the source of order 1024 of
the exceptional map of degree 16; `--node ID` selects further actions. Both
checks reproduce committed files and need only the standard library.

The program for degree 8 checks every assignment of generators and every
conjugation of a subgroup to a listed action, which proves that the list of
transitive 2-groups of degree 8 is complete. The program for edges demonstrates
a compressed method on every transitive subgroup of index two of `16T1086`:
membership of the conjugated generators and the orders of the groups force
equality. It uses packed tables and small witnesses for rejection. This covers
the subgroups of that one action, not the whole list for degree 16.

A certificate for an action, the completeness of a list of actions, and the
correctness of the certificates for its normal subgroups are separate claims;
producing a Cayley certificate for an action establishes only the first.

### Certificates by Schreier words for degree 16

```sh
python3 -B computations/python/export_lean_schreier_actions.py --source b16_1086
python3 -B scripts/check_lean.py SymmetricSubgroupAsymptotics/GeneratedSchreierActions/Source16T1086.lean --log-dir ../lean-check-logs
```

The program selects one action and limits its search for words, the number of
assignments and the size of its output. The subgroups of index two are
generated by two Schreier words for each generator; relations, preserved
colourings of the points and words in both directions certify each assignment.
Neither the order of the source nor a table of its elements is used. The
examples `b2_1`, `b4_3`, `b16_1025`, `b16_1026` and `b16_1082` to `b16_1101`
have passed the Lean check, and the twenty-two examples of degree 16 also have
checked bindings to the common list. A complete proof for degree 16 by this
method would need all 1,427 sources and their bindings; it is unfinished, and
the final Lean theorems do not use it.

To write one source of degree 16 and its binding with one bounded search, use
`--with-source`:

```sh
python3 -B computations/python/export_lean_schreier_bindings.py --source b16_1087 --with-source --max-states 1024 --max-assignments 64 --max-word-length 256 --max-cache-states 65536 --max-cache-bytes 67108864
python3 -B computations/python/export_lean_schreier_bindings.py --source b16_1087 --with-source --check --max-states 1024 --max-assignments 64 --max-word-length 256 --max-cache-states 65536 --max-cache-bytes 67108864
```

Both programs reuse forward searches for the target generators within one run;
continuing the same breadth-first search keeps the words shortest, and all the
Lean equations are still required. `--max-states` limits each search, and
`--max-cache-states` and `--max-cache-bytes` limit the cache as a whole (by
default 65,536 states and 64 MiB). Exceeding a limit stops the program before
any file is written; it is never treated as a proof that an element is not in a
subgroup. The byte limit counts the Python objects kept, not the interpreter or
temporary storage, so it is not a limit on resident memory, and one insertion
that resizes a container may exceed it just before the program stops. Nothing is
cached between runs or written as a table of a group.

Both files are checked against the limits before either is written, and each
is replaced atomically. Check `Source16T1087.lean` and then `Binding16T1087.lean`
separately. The program reports the numbers of branches and the sizes of the
words. In this example all 64 assignments are kept, 32 of them rejected by
relations; the type of assignments is explicit in each Boolean proof. The
checked bindings at indices 891–912 form two leaves,
`Bindings0891Count0011.lean` and `Bindings0902Count0011.lean`, and their join
`Bindings0891Count0022.lean`. A leaf is written with
`export_lean_schreier_assembly.py --slice 891 11 --receipt-dir ../lean-check-logs`
only after all the modules it imports have current records of successful
checks; a larger slice imports its two checked halves (the join above uses
`--slice 891 22`). Two of the 128 leaves and one of the 127 joins are checked.
The theorem `Complete16` would need all of them.

The common generator data for degree 16 can be rebuilt in pieces:

```sh
python3 -B computations/python/export_lean_action16_data_chunks.py --chunk 0
python3 -B scripts/check_lean.py SymmetricSubgroupAsymptotics/GeneratedAction16/DataChunk000.lean --log-dir ../lean-check-logs
```

Each piece contains at most 32 tuples of generators; check them one at a time.
The mode `--assemble --receipt-dir ../lean-check-logs` replaces `Data.lean` only
after every piece matches its generator and has a current record of a
successful check; then check `Data.lean` itself. The indices, names of
generators and the expression for the action are unchanged. These are
definitions of data, not a proof that the list of actions is complete.

### Composition series of selected primitive groups

The program reads the record of one primitive group from the committed data for
primitive groups, keeping the generators of the group and of every term of the
recorded composition series in their order. First run the small example:

```sh
python3 -B computations/python/export_lean_prime_composition.py --degree 3 --index 2 --max-order 6 --max-total-rows 16 --max-operations 200 --max-word-letters 1000 --max-output-bytes 131072 --max-seconds 30
python3 -B scripts/check_lean.py SymmetricSubgroupAsymptotics/GeneratedPrimeComposition/Primitive3P2.lean --log-dir ../lean-check-logs
```

`--check` reproduces the selected source without writing it. The optional
`--expect-row-sha256` fixes the exact decompressed line, including its newline;
the header of the output records this checksum and the checksum of the
compressed data. Each run selects one degree and index; there is no bulk mode.

The program limits each search for a group, the total number of rows, the
numbers of generators, the lengths of words, the operations, the letters kept,
and the sizes of input and output. Its time checks are cooperative and do not
limit resident memory. A rejected request leaves the previous output unchanged,
so an existing file is no evidence that a new request succeeded. All checks
finish before the selected source is replaced atomically.

Lean expresses each generator of the series as a word in the generators of the
group. Numeric codes of permutations, sparse transitions for right
multiplication by generators and strictly decreasing ranks of parents then
construct the elements of the group through a checked reflection theorem.
Small checks of rows are separate declarations, elaborated synchronously to
limit pending proof tasks. The orders of the subgroups, the inclusion of
generators, normality, prime indices and both end points give a composition
series of the group. Every chief series has at most as many factors of order
three as this series. Ranks, orders and labels in the JSON file are never
assumed.

The examples of degree three with index two and of degree nine with index six
have passed the Lean check with the default limits. The second has the orders
`1,3,9,18,36,72,216` and gives the bound three for chief series. These are
single groups, not a complete list of primitive groups; the program rejects
steps of composite index, and the recognition of all groups, nonabelian simple
factors, bounds for normal generators and completeness are separate matters.

### Factors of order three in primitive groups of degree at most 44

This certificate is smaller than the composition series above. It checks the
order of each primitive group of degree at most 44 and the exponent of 3 in it,
in five pieces of fewer than 80 rows:

```sh
python3 -B computations/python/export_lean_primitive_composition_bound.py --chunk 0
python3 -B computations/python/export_lean_primitive_composition_bound.py --chunk 1
python3 -B computations/python/export_lean_primitive_composition_bound.py --chunk 2
python3 -B computations/python/export_lean_primitive_composition_bound.py --chunk 3
python3 -B computations/python/export_lean_primitive_composition_bound.py --chunk 4
```

Check the modules `PrimitiveCompositionBoundedRows*` one at a time with
`scripts/check_lean.py`, then `PrimitiveCompositionBoundedReceipt.lean`. The
program requires exactly 336 distinct, sorted PrimGrp locators. Every group
other than $A_n$ and $S_n$ in their natural actions must satisfy
`10 v_3(|G|) <= 3 degree` in the range of Lemma S3.3; the orders of the
alternating and symmetric groups are sent to a separate proof for natural
actions. The correspondence with the published classification is a separate
matter; the final Lean theorems do not depend on it.

### Quotients by the socle

For Theorem S5.2 the certificate uses the orders of each group and of its socle,
the factorization `|G| = |G:S| |S|`, and the inequality `2 |G:S| <= degree(G)`.
The 116 rows are split into four pieces by degree, so that no reduction expands
the whole table:

```sh
python3 -B computations/python/export_lean_primitive_bounded_index.py --chunk 0 --check
python3 -B computations/python/export_lean_primitive_bounded_index.py --chunk 1 --check
python3 -B computations/python/export_lean_primitive_bounded_index.py --chunk 2 --check
python3 -B computations/python/export_lean_primitive_bounded_index.py --chunk 3 --check
python3 scripts/check_lean.py --log-dir ../lean-check-logs SymmetricSubgroupAsymptotics/PrimitiveBoundedIndexReceipt.lean
```

The program selects the primitive groups of degrees 5–29 with simple nonabelian
socle, rejects repeated locators and failed inequalities, and records the
checksum of the compressed data. Lean checks every factorization and
inequality. The certificate does not claim that the list is complete; that is
the published classification, recorded separately in
`PublishedBoundedPrimitiveCatalogueClassification`, from which Lean derives
the order of the quotient by Lagrange's theorem. The final theorems use the
weaker inequality $3q\le2r$ instead
([formal/README.md](../formal/README.md#results-replaced-by-other-arguments)).

### Certificates for all pairs in degree eight

```sh
python3 computations/python/export_lean_normal_registry.py --check
python3 computations/python/export_lean_pair_frames.py --check
python3 computations/python/export_lean_pair_local.py --check
python3 computations/python/export_lean_pair_installed.py --check
python3 computations/python/export_lean_normal_characters.py --check
python3 computations/python/export_lean_finite_entry8.py --check
python3 -B scripts/check_lean.py SymmetricSubgroupAsymptotics/BinaryFiniteEntryCoverage8.lean --log-dir ../lean-check-logs
```

These programs reproduce all 203 normal subgroups of transitive 2-groups of
degree 8 outside $\mathcal A$ with their certificates: 190 of type `pair`, 10 of
type `character` and three maps of case (iv). The Lean kernel checks both the
completeness and each certificate. A `pair` certificate keeps its central
subgroup, its full preimage, the faithful quotient and the degree; a `character`
certificate checks the central involutions of the quotient and the integer
inequality, while the bound for characters is a separate theorem. The eight
actions of $\mathcal A$ of degree 8 are listed explicitly in the theorem.

### Eight or sixteen blocks of size four

The [frames package](frames/README.md) checks every induced module, all 812
invariant submodules over $\mathbb F_2$, and the 38 witnesses with subgroups of
odd order and normalizer elements. Its constructions prove completeness for the
imprimitive tops; for the primitive tops it relies on the classification.

```sh
python3 computations/frames/run_frames.py
python3 computations/frames/negative_controls.py
```

The controls require that an omitted invariant submodule and a false fixed
space are rejected. They work on temporary copies.

### Conjugacy classes of 2-groups of degree eight

The program `python/export_lean_conjugacy_cover_selected.py` reads one committed
Cayley source with at most 128 rows and writes conjugating elements and
equalities of points. Each run selects one source; `--check` compares its output
without writing. For example, after checking the Cayley source:

```sh
python3 -B computations/python/export_lean_conjugacy_cover_selected.py --source 8T15 --write
python3 -B scripts/check_lean.py SymmetricSubgroupAsymptotics/GeneratedPrunedActions/ConjugacyCover8T15.lean --log-dir ../lean-check-logs
python3 -B computations/python/export_lean_conjugacy_cover_selected.py --source 8T15 --check
```

The table of classes uses the sources 8T15, 8T16, 8T17, 8T18, 8T19, 8T20, 8T21,
8T22, 8T26, 8T27, 8T28, 8T29, 8T30, 8T31 and 8T35; the other eleven groups of
degree 8 use their orders. The generated files are ignored by git and are
reproduced from the program and the committed sources. The program keeps fixed
limits on rows, edges, operations, time and bytes.

`BinaryConjugacyClassTable8` checks these bounds for the classes, and
`BinaryActionCoverage8` proves that the list is complete from the Sylow
subgroup and the certificates for all subgroups of index two.
`BinaryPermutationClassBound` uses this as the base case of an induction on
blocks, proving `card(ConjClasses G)^7 ≤ 5^(2*card X)` for every finite 2-group
`G` acting faithfully on `X`. Library labels and the success of the program are
not assumptions, and this theorem does not claim the bound $(38/25)^n$.

### Modules for the tops

`python/emit_lean_pair_top_selected_module_generators.py` accepts
`--word-orbit-cover` for modules of degree six or eight. Instead of listing
stabilizers in the acting group, it gives a word in the generators for each
vector over $\mathbb F_2$, at most 256 of them. Lean checks that each word sends
the representative of its orbit to the stated vector; the certificates for
cyclic spans and joins then give every invariant submodule. The natural actions
of $A_8$ and $S_8$ on eight blocks of size four use this method.

When the module for a top lives in a namespace, `--top-module` names the
imported module and `--top-namespace` names its declarations `Source`, `group`,
`generators`, `originalEquiv`, `ambient` and `ambient_full`. The option with
words does not need `source_card`. The groups and actions are those of the
data, and every generated file must pass `scripts/check_lean.py`.

The program for the coupled bound checks the bound four directly for every
admissible triple. The stored bound on composition multiplicities is a
different quantity and is not used for it.

The program that writes the socles of the quotients checks membership with a
partial inverse table: each listed normal subgroup has its bit set in a mask,
and every set bit corresponds to a listed subgroup. These two identities,
checked by the kernel, replace repeated searches for witnesses of membership.

### Normal subgroups of the transitive 2-groups of degree eight

These two programs reproduce the additional lists of normal subgroups, and the
short words that generate normal subgroups, used in the Lean proof of the
exceptional case of degree eight in Roney-Dougal and Tracey's classification of
excess:

```sh
python3 computations/python/export_lean_rdt_degree_eight_normal_registry_selected.py --master 8T28 --root . --output-dir ../rdt-eight-witnesses/registry --receipt ../rdt-eight-witnesses/registry.json
python3 computations/python/export_lean_rdt_degree_eight_normal_words.py --master 8T28 --root . --output-dir ../rdt-eight-witnesses/words --receipt ../rdt-eight-witnesses/words.json
```

Each run selects one source. The new lists are for `8T28`, `8T29` and `8T31`,
each with 64 elements. The program for words also handles the other sources of
degree eight that are not exceptional, with at most 128 elements. Both enforce
fixed limits on operations and time, require an explicit output directory, and
keep optional records outside the repository. They use the standard library
and the existing selected emitters, and run neither GAP, nor a compiler, nor a
bulk job.

The run for `8T28` reproduces exactly its checked states, its list and its
source of words. Lean proves independently that the lists are complete and that
every word is correct. `RDTDegreeEightExceptionalProof` combines all 26 actions
and the Heisenberg group, so neither the success of a program nor a group
library is used.

### Subgroups of GL(3,2)

The program `python/emit_general_three_two_coverage.py` builds the 168
invertible matrices and 15 classes of subgroups. Its 2,520 certificates for
adjoining one element use words in both directions. Lean checks these equations
on the matrices and proves completeness by a general theorem on closure under
adjoining elements. Invariant vectors or linear forms exclude 12 classes as
point stabilizers of primitive affine groups, and explicit intertwining linear
maps identify the other three with fixed groups.

To reproduce the certificate in a new directory:

```sh
python3 computations/python/emit_general_three_two_coverage.py \
  --output-dir /tmp/gl3-two-proof > /tmp/gl3-two-receipt.json
python3 computations/python/find_general_three_two_invariant_flags.py \
  --receipt /tmp/gl3-two-receipt.json
python3 computations/python/find_general_three_two_affine_bindings.py \
  --receipt /tmp/gl3-two-receipt.json
```

The programs refuse a group of order above 168 and have explicit limits on
operations, size and time. They need neither GAP nor a library. Their output is
untrusted until checked; the checked result is
`PrimitiveAffineDegreeEightCanonicalComplements.catalogue_locator`. This proves
the statement about point stabilizers in degree eight, not the classification of
all transitive groups of degree eight.
