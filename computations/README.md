# Reproducible computations

These programs check finite witnesses and exact arithmetic used by the
[proof blueprint](../docs/blueprint/README.md). The complete binary menu checks
finite coverage using explicit closure witnesses. Other packages check the
nonbinary, primitive/rank and constructive block inputs; local fixtures have
their separately stated scopes. They do not prove the general capacity theorem or the
subgroup asymptotic, and they are not formal proofs. The scripts that found
the data of the Lean certificates are described in the last section. No CI is
used.

Run from the repository root with Python 3.9 or later:

```sh
python3 computations/python/verify_degree16_quotient.py
python3 computations/python/verify_c1_incidence.py
python3 computations/python/verify_simultaneous_transport.py
python3 computations/python/critical_coefficients.py --check --max-degree 24
```

The four programs use only the Python standard library. Their paths do not
depend on the current working directory. The degree-16 verifier reads its
committed JSON by default and accepts an alternative certificate path;
the two incidence fixtures construct their finite inputs directly.

| Program | Expected mathematical verdict and limit |
|---|---|
| verify_degree16_quotient.py | The literal onto map has the exact kernel, proper subdirect image and stated invariants. No catalogue identification or complete-menu claim. |
| verify_c1_incidence.py | 238 finite assertions: S3/S4 oriented split marks and inverse-complement counts, a shared A4/C3 construction and a nonsplit C9 control. A necessary regression, not the universal c=1 theorem. |
| verify_simultaneous_transport.py | 979 finite assertions, including action multiplication: 36 distinct three-coordinate full-preimage transports preserve one joint quotient and positive C4 support. This does not check the asymptotic decoration cost. |
| critical_coefficients.py --check | Exact coefficient recurrence agrees with the separate orbit-colour sum through rank 20; Gaussian recurrence agrees with the product formula. Prints CSV containing exact benchmark L_n, not actual subgroup counts. |

For the complete binary witness and coverage replay:

```sh
python3 computations/gap/finite_menu.py verify
```

This checks every transitive binary action at degrees 2, 4, 8 and 16, every
normal outside the fixed base alphabet, the actual local witnesses and all
original symmetric normalizers. Action coverage uses Sylow/index-two closure;
normal coverage uses central-involution closure. The checker does not query
a group catalogue or call `NormalSubgroups`. Candidate production, bounded
controls and the precise scope are in [FINITE_MENU](gap/FINITE_MENU.md).

For the carrier normal profiles, master maps and exact rational inequalities:

```sh
python3 computations/python/verify_carrier_transitions.py
python3 computations/gap/run_carrier_checks.py
```

The [carrier package](gap/CARRIER_CHECKS.md) checks 14,008 literal kernels,
their full profiles and normal coverage, seven master quotient maps, exact
profile reductions and both rational cone certificates. Its group and numeric
checks supply different premises of the mixed-family estimate.

For the other finite theorem inputs:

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

The [certificate inventory](../certificates/README.md) links each schema and
producer. Normal and module completeness, actual map verification and
original physical weights are explicit parts of these contracts. Primitive
and transitive catalogue inputs are pinned as documented. Nonbinary
`--catalogue` and pair-top `--classifiers` check catalogue-to-data
correspondence; they use the classifications, not prove them. The pair-top
`--constructors` rebuilds the 24/29/15 imprimitive domains and checks their
actual permutation conjugacies. Some full
replays take several minutes. No adjacent research file is needed.

For the separate local GAP chart and shared-source checks:

```sh
python3 computations/gap/run_local_checks.py
```

This discovers `gap` or `sage --gap` on PATH; `--gap-command` selects another
executable command without a shell. GAP 4.13.1 has been tested. Default checks
use literal permutations and require no catalogue identification: 454 local
chart assertions and 894 shared-source assertions. The optional catalogue
locator mode and degree-8 candidate generator are documented in the
[GAP package](gap/README.md).

The GAP runner rejects process errors and missing mathematical verdicts,
including GAP errors that otherwise leave a successful process exit status.
All Python checks also fail with a nonzero exit status on rejection. Finite
witness correctness and exhaustive action/normal coverage have separate checks,
as described in [FINITE_CERTIFICATES](../docs/blueprint/FINITE_CERTIFICATES.md).

No old research scripts, catalogues, logs or generated results outside this
directory tree are runtime inputs. These commands provide local computational reproduction with the documented
runtimes, not a kernel-checked proof.

## Zero-ternary induced frames

The [frame package](frames/README.md) checks every literal induced frame,
all 812 binary invariant submodules, and the 38 odd-subgroup/normalizer
witnesses. Its separate constructors establish the bounded imprimitive
coverage; primitive completeness uses the stated classification input.

```sh
python3 computations/frames/run_frames.py
python3 computations/frames/negative_controls.py
```

The negative controls require that an omitted invariant module and a false
fixed-space witness are rejected. They operate on temporary copies.

## Producers of the Lean certificates

The `export_lean_*`, `emit_lean_*` and related scripts in `python/` found the
data of the generated Lean files of the proof: literal permutations, Cayley
tables, normal-subgroup registries, and the words that bind them to the
original groups. They write the Lean 4.30 form of these files, at their Lean
4.30 paths under `formal/SymmetricSubgroupAsymptotics/`.

The files in `formal/` are this output ported to Lean 4.35 and sorted into
folders. A folder `GeneratedX/` is now `Certificates/X/`. Each numbered family
was merged into one file, or into a few for the largest families, with each
former file in its own section. For
example, `GeneratedAction16/DataChunk000.lean` to `DataChunk040.lean` are now
`Certificates/Action16/DataChunk000To040.lean`.

The proof does not depend on these scripts. The generated data are untrusted
witnesses, and Lean checks every equation in them when the proof is built (see
the [Lean proof](../formal/README.md)). The scripts are kept as the record of
how the data were found. Several of them no longer run, because the Lean files
they read or compare against have changed. They write into `formal/`, so run
them only in a separate copy of the repository.

Paths below are relative to `formal/SymmetricSubgroupAsymptotics/`.

### Exceptional carrier charts

`export_lean_carriers.py` produced the four exceptional carrier charts from the
committed binary menu, with their physical block words: 16T1086 in
`Certificates/Carrier16T1086/`, and 8T16, 8T20 and 8T21 in
`Binary/BinaryExceptional8T.lean`. Each row search stops before 1024 rows. The
degree-sixteen alpha graph has exactly 1024 rows, its beta graph and quotient
have 256, its axis has four, and its carrier kernel has one. Each degree-eight
chart has at most 64 rows in a table.

Lean checks the permutations, inverse rows, Cayley transitions and generator
words. It proves the exact quotient images, both original kernels, reversible
transport with arbitrary exterior groups, and the literal block projections
(`Binary/BinaryExceptionalCarriers.lean`). These charts do not establish
complete finite-menu coverage.

### Degree-sixteen carrier masters

The five masters 1082, 1083, 1084, 1332 and 1547 have small certificates in
`Binary/Carrier/`:

- `export_lean_derived_square_words.py`: original-generator square words
  (`BinaryCarrierDerived16T.lean`). Lean checks each square-word equation and
  derives the evaluation-kernel identity on the literal original group.
- `export_lean_derived_group_words.py`: the derived group, at most 64 elements,
  by original generator words, checked transitions and whole-group conjugation
  (`BinaryCarrierDerivedOrder16T.lean`).
- `export_lean_carrier_rank.py`: rows that cover every derived element
  commuting with one original element (`BinaryCarrierRank16T.lean`). The
  general centralizer theorem then bounds the heads of all original derived
  normal subgroups.

### Menu roots, Cayley tables and the degree-eight registry

`export_lean_wreath_roots.py` produced short two-way generator words for the
original degree-2, 4, 8 and 16 menu roots (`Binary/BinaryMenuRoots.lean`).
Lean proves their Sylow property from a faithful iterated-wreath action and its
exact order.

`export_lean_menu_cayley.py` produced faithful numeric permutation codes,
generator transitions and well-founded parent paths for the menu actions
(`Binary/BinaryMenuCayley.lean`). These give executable finite groups and exact
equivalences with the original generated permutation groups.

`export_lean_action_registry.py` produced the degree-eight registry
(`Binary/BinaryActionRegistry8.lean` and `Binary/BinaryActionChildren8T.lean`).
Lean checks every original-generator assignment and all original-point child
conjugacies, which proves that the registry covers every transitive binary
action of degree 8 (`Binary/BinaryActionCoverage8.lean`).

`export_lean_action16_data_chunks.py` produced the generator tuples of the
common degree-sixteen action family, at most 32 per chunk
(`Certificates/Action16/`). These are data definitions, not an action-coverage
proof.

### Degree-eight normal states

`export_lean_normal_registry.py`, `export_lean_pair_frames.py`,
`export_lean_pair_local.py`, `export_lean_pair_installed.py`,
`export_lean_normal_characters.py` and `export_lean_finite_entry8.py` produced
all 203 original nonbase normal states in degree eight and their finite
branches: 190 physical pair certificates, 10 central-involution character
criteria, and three transport charts (`Certificates/Normal8/`,
`Certificates/Pair8/` and `Certificates/Character8/`). Lean checks both
exhaustion and each original binding (`Binary/BinaryFiniteEntryCoverage8.lean`).

A pair certificate retains the literal central cut, the complete fixed
preimage, a faithful quotient cover and the physical width. A character
criterion checks the central involutions of the actual quotient and an exact
integer gap. The analytic character estimate is a separate theorem.

`export_lean_conjugacy_cover_selected.py` produced original-group conjugators
and original-point equalities for 8T15 to 8T22, 8T26 to 8T31, and 8T35, one
Cayley source of at most 128 rows at a time
(`Certificates/PrunedActions/ConjugacyCover8T.lean`). The other eleven
degree-eight entries use their certified orders.
`Binary/BinaryConjugacyClassTable8.lean` checks these class bounds, and
`Binary/BinaryPermutationClassBound.lean` proves
`card(ConjClasses G)^7 ≤ 5^(2*card X)` for every finite faithful binary
permutation action.

`export_lean_rdt_degree_eight_normal_registry_selected.py` and
`export_lean_rdt_degree_eight_normal_words.py` produced the normal registries
of 8T28, 8T29 and 8T31 (`Certificates/RDTNormal8T28/` and the like) and short
ambient normal-generation words (`Binary/RDT/RDTDegreeEightNormalWords8T.lean`).
Lean proves normal coverage and every word equation.
`Binary/RDT/RDTDegreeEightExceptionalProof.lean` combines all 26 actual action
branches with the intrinsic Heisenberg model.

### Primitive receipts

`export_lean_primitive_composition_bound.py` produced the exact group order and
its 3-adic valuation for every primitive group of degree at most 44 in the
catalogue, 336 rows (`Primitive/PrimitiveCompositionBoundedRows.lean`). Lean
checks `10 v_3(|G|) <= 3 degree` for every row in the range of the theorem
other than the natural alternating and symmetric groups, which have a symbolic
proof (`Primitive/PrimitiveCompositionBoundedReceipt.lean`).

`export_lean_primitive_bounded_index.py` produced the 116 primitive groups of
degree 5 to 29 with a simple nonabelian socle `S`, with the exact orders of the
group and the socle (`Primitive/PrimitiveBoundedIndexRows.lean`). Lean checks
`|G| = |G:S| |S|` and `2 |G:S| <= degree` for each
(`Primitive/PrimitiveBoundedIndexReceipt.lean`).

### Pair-top modules

`emit_lean_pair_top_selected_module_generators.py` and the other
`emit_lean_pair_top_*` scripts produced the module certificates of the pair-top
quotients in `Primitive/Affine/DegreeTwo/`. With `--word-orbit-cover`, a
degree-six or degree-eight module gets an explicit generator word for each
binary vector, at most 256 of them. Lean checks that each word sends its orbit
representative to the stated vector, and cyclic-span and join certificates
then recover every invariant submodule. The natural `A_8` and `S_8`
paired-eight packages use this route.

### Subgroups of GL(3,2)

`emit_general_three_two_coverage.py` constructs the 168 invertible matrices and
15 subgroup classes of GL(3,2), with 2,520 single-element adjunction
certificates in words in both directions (`GroupTheory/GeneralThreeTwo*.lean`).
Lean checks these equations on the actual matrices and proves coverage by a
general adjunction-closure theorem. `find_general_three_two_invariant_flags.py`
finds the fixed vector or covector flags that exclude 12 classes from primitive
affine complements, and `find_general_three_two_affine_bindings.py` finds
the linear intertwiners that bind the other three to the canonical groups
(`Primitive/Affine/PrimitiveAffineDegreeEightCanonicalComplements.lean`).

### Certificates the proof does not use

`export_lean_generator_edges.py` (index-two children of 16T1086 by packed
generator edges), `export_lean_schreier_actions.py`,
`export_lean_schreier_bindings.py` and `export_lean_schreier_assembly.py`
(Schreier-word certificates for the degree-sixteen registry), and
`export_lean_prime_composition.py` (composition series of selected primitive
groups) produced certificates for arguments that the proof does not use.
