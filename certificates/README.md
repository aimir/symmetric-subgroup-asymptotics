# Finite certificates

This directory holds the data for the finite computations of the proof
(Appendix A of the paper). Each dataset lists explicit permutation groups,
their normal subgroups and homomorphisms between them, and the inequalities
that the proof needs for them. The `data/` files are the datasets, `schema/`
describes their formats and what the checkers verify, and
`manifests/finite_witnesses.json` records the size and SHA-256 checksum of
every data file, schema and checker. A checksum identifies a file; it is not
evidence that the data are correct or complete.

For each dataset there are three questions: whether each record has the stated
property, whether the records cover every case the proof needs, and whether
the finite statement implies the estimate in the paper. The checkers answer
the first; the schemas explain how the second is proved; the third is proved
in the paper. The page [What is proved, computed and assumed](../ASSUMPTIONS.md#finite-computations)
discusses this in general. The Lean proof does not use these files as
hypotheses; it checks its own versions of the data in the Lean kernel.

## Transitive 2-groups of degree at most 16

[`binary_menu.jsonl.gz`](data/binary_menu.jsonl.gz) lists the transitive
2-groups $U$ of degree 2, 4, 8 and 16 and all their normal subgroups $N$,
except for the 17 actions of the list $\mathcal A$ of Section 8 (the four
critical actions, the regular action of $C_4$ and the twelve exceptional
actions), which are fixed in [`base_alphabet.json`](data/base_alphabet.json).
For each pair $(U,N)$ it gives one of the four certificates of Lemma S18.7: a
system of blocks of size two with a suitable subspace, a faithful permutation
representation of $U/N$ of smaller degree, a bound for the centre of $U/N$, or
an epimorphism from a subdirect product with many noncritical points. It also
records the normalizer of each action in its symmetric group.

Completeness is proved as in Lemma S18.5: the list of actions contains a Sylow
2-subgroup of each symmetric group and is closed under transitive subgroups of
index two, and each list of normal subgroups contains the trivial subgroup and
is closed under central extensions of order two. The checker verifies these
two closure properties; it uses no group library and not GAP's function
`NormalSubgroups`. See the [schema](schema/binary_menu.md) and the
[instructions](../computations/gap/FINITE_MENU.md).

    python3 computations/gap/finite_menu.py verify

The proof of the exceptional case of degree eight in Roney-Dougal and
Tracey's classification of excess (`publishedDegreeEightExceptional` in Lean)
is checked entirely by the Lean kernel. It runs over all 26 transitive
2-groups of degree eight. For 25 of them, short words generating normal
subgroups show that they are not exceptional; three small lists of normal
subgroups are needed for `8T28`, `8T29` and `8T31`. The exceptional group, a
Heisenberg group (`E8` in the Lean sources), is identified by its action, its
centre and its derived subgroup. The
[commands that produce these witnesses](../computations/README.md#normal-subgroups-of-the-transitive-2-groups-of-degree-eight)
write only to directories chosen explicitly, and the Lean proof does not
depend on GAP or on a group library.

## The twelve exceptional actions

These data support the joint count of Section S20 (Theorem S20.15).

* [`carrier_normals.jsonl.gz`](data/carrier_normals.jsonl.gz) lists all
  14,008 normal subgroups of the eight masters of Section S20, with the row
  of each.
* [`carrier_master_maps.json`](data/carrier_master_maps.json) gives seven
  epimorphisms from masters onto the exceptional actions of degree eight.
* [`carrier_transitions.json`](data/carrier_transitions.json) contains the
  numerical reduction of Section S21: the grouping of the rows into colours
  and the rational certificates for the final quadratic inequality.
* [`carrier_socket.json`](data/carrier_socket.json) records further
  invariants of the twelve exceptional actions and checks for pullbacks along
  $C_4$.

The lists of normal subgroups are complete by the same closure under central
extensions of order two. The group checks use GAP; the inequalities are checked
in exact rational arithmetic. Both checks are needed. See the schemas
[for the masters](schema/carrier_transitions.md) and
[for the invariants](schema/carrier_socket.md), and the
[instructions](../computations/gap/CARRIER_CHECKS.md).

    python3 computations/python/verify_carrier_transitions.py
    python3 computations/gap/run_carrier_checks.py

## Other finite lists

| Dataset | Contents | Used in | Documentation |
|---|---|---|---|
| Primitive groups and relative ranks ([`primitive_rank.jsonl.gz`](data/primitive_rank.jsonl.gz)) | 7,599 actions and 21,806 normal subgroups: transitive groups for Theorem S3.1, primitive groups up to degree 44, the cases of Theorems S5.2, S6.7 and S9.9, and supplementary witnesses for eleven actions of degree 6 or 12 | Sections S3, S5, S6, S9 | [schema](schema/primitive_rank.md), [instructions](../computations/gap/PRIMITIVE_RANK.md) |
| Actions on 12 or 16 blocks of size two (`pair_top_*.json*`) | 391 actions on the blocks, all their invariant subspaces over $\mathbb F_2$, and 4,623 normal subgroups | Section S11 | [schema](schema/pair_top_certificates.md), [instructions](../computations/gap/pair_top_checks.md) |
| Four blocks of size two with action $A_4$ or $S_4$ on the blocks ([`four_block.json.gz`](data/four_block.json.gz)) | 10 actions, 72 normal subgroups and five quotient maps | Proposition S12.8 | [schema](schema/four_block.md) |
| Eight or sixteen blocks of size four with no 3-part in the kernel (`computations/frames/`) | 30 induced modules over $\mathbb F_2$ with all 812 submodules, and 38 Sylow 3-subgroups with normalizer elements | Lemma S13.3 | [schema](../computations/frames/SCHEMA.md), [instructions](../computations/frames/README.md) |
| Critical actions | Normalizer orders and the orthogonal groups of Lemma 4.3 | Section 4 | [schema](schema/carrier_socket.md) |

The following datasets are not used by the paper, which handles these cases by
general arguments; they remain as independent checks.

| Dataset | Contents | Documentation |
|---|---|---|
| Transitive groups of degree 16 that are not 2-groups (`nonbinary_*.json*`) | 527 actions and 9,249 normal subgroups, with character certificates | [schema](schema/nonbinary_certificates.md), [instructions](../computations/gap/NONBINARY_CHECKS.md) |
| Six blocks of size two ([`six_block.json.gz`](data/six_block.json.gz)) | 182 actions and 2,476 normal subgroups | [schema](schema/six_block.md), [instructions](../computations/gap/SIX_BLOCK.md) |
| Two blocks of size nine with affine action on a block (`affine9_structure.json.gz`, `nonbinary_affine9_*`) | 98 actions and 1,823 normal subgroups | [construction](schema/affine9_structure.md), [characters](schema/nonbinary_affine9_certificates.md), [instructions](../computations/gap/AFFINE9_STRUCTURE.md) |

Theorem S12.14 and Proposition S12.12 use the uniform bounds of Propositions
S12.11 and S12.13 instead of the lists for degree 16 and for six blocks.
These bounds avoid the lists of 527 and 182 actions but still use finite data:
the primitive groups of degree six, and the 24 transitive groups of degree
eight with the module data of Lemma S11.6(iii).

How completeness is proved differs between the datasets. The primitive and
transitive lists use the classifications in the libraries PrimGrp and
TransGrp ([LITERATURE.md](../provenance/LITERATURE.md#classifications-of-small-groups)).
The lists for 12 and 16 blocks of size two combine these classifications with
constructions described in their schema. The lists for four and six blocks of
size two, and for two blocks of size nine, are constructed and proved complete
by the checkers. The lists of normal subgroups are proved complete by closure
under central extensions, by closure under normal closures of conjugacy
classes, or as intersections of kernels of irreducible characters, as each
schema states; the primitive and relative-rank data and the local groups of
the blocks of size nine use GAP's `NormalSubgroups`. Characters, conjugacy
classes and normalizers are computed by GAP.

For Lemma S13.3 the paper needs less than these data. For the twenty relevant
actions of degree eight it uses one Sylow 3-subgroup and one element of its
normalizer; four blocks of size four need no computation; and the primitive
actions of degree 16 use subgroups with at most four orbits. The complete
lists of submodules in this dataset are an independent check of the bounds for
eight blocks. Their completeness is proved by closure under cyclic submodules;
the completeness of the 22 primitive groups of degree 16 uses PrimGrp, and the
29 imprimitive actions on sixteen blocks are constructed.

## The four exceptional pairs of Lemma S18.7

Case (iv) of Lemma S18.7 is needed for four pairs $(U,N)$. For each, the data
give $U$, $N$, a subdirect product $P$ of actions in $\mathcal A$, and maps
$\alpha\colon U\to Q$ and $\beta\colon P\to Q$ onto the same quotient $Q=U/N$.

**Degree 16.** [`degree16_quotient.json`](data/degree16_quotient.json) defines
$U$ (`16T1086`), $N$ and $P$ by permutations of the same sixteen points, and
$\pi\colon U\to P$ by the images of the generators. The checker verifies:

* $U$ is transitive of order 1024, and $\pi$ is onto with kernel $N$ of order 4;
* $P$ has order 256 and four orbits of length four, on which it acts as the
  regular $C_4$ and three times as the natural $D_8$;
* so $P$ is a proper subdirect subgroup of $C_4\times D_8^3$, which has order
  2048; the relations between the factors are those of the given permutations;
* the degree is unchanged, and the orbit with action $C_4$ gives 4 of the 16
  points in noncritical orbits;
* $Z(P)=\Phi(P)\cong C_2^4$, $P'\cong C_2^3$, and $P$ has exponent four.

The checker uses only the Python standard library:

    python3 computations/python/verify_degree16_quotient.py

An optional argument selects another file. Malformed or rejected data give a
nonzero exit status. See the [schema](schema/degree16_quotient.md).

**Degree 8.** [`degree8_quotient_charts.json`](data/degree8_quotient_charts.json)
gives the three actions `8T16`, `8T20` and `8T21` of order 32, their normal
subgroups of order 2, and maps from each of them and from `8T27` (order 64)
onto the same group of order 16. This quotient is encoded by its regular
representation of degree 16 only to write the maps as permutations; $P$ still
has degree eight. The GAP package checks the four maps and 97 controls with an
additional factor, and also runs a small test of the count of homomorphisms
from $A_4$ onto $C_3$ used for orbits with action $C_3$:

    python3 computations/gap/run_local_checks.py

See the [GAP instructions](../computations/gap/README.md) and the
[scope of the finite checks](../docs/blueprint/FINITE_CERTIFICATES.md).

**Use in the proof.** For any group $J$ and any subgroup $H\le U\times J$
containing $N\times1$, the map $\pi\times\mathrm{id}_J$ satisfies
$H=(\pi\times\mathrm{id}_J)^{-1}((\pi\times\mathrm{id}_J)(H))$, since its kernel
is $N\times1$. So a subgroup is determined by its image, together with all its
correlations with $J$. The counting argument that uses this (Sections S19 and
S20) is proved in the paper. The checkers establish the four maps; they do not
check the library identifiers, show that $N$ is the only suitable normal
subgroup, or prove the counting estimate. The four maps are also proved in Lean
([`BinaryExceptionalCarriers`](../formal/SymmetricSubgroupAsymptotics/BinaryExceptionalCarriers.lean)).

## Subgroups of GL(3,2)

The Lean modules `GeneralThreeTwoCayley`, `GeneralThreeTwoSubgroupRows` and
fifteen further modules list the subgroups of GL(3,2), which has order 168,
and `GeneralThreeTwoSubgroupCoverage.complete` proves that their fifteen
conjugacy classes are all of them, without using a group library. Invariant
nonzero vectors or linear forms rule out twelve classes, and explicit
intertwining linear maps identify the other three as C7, C7:C3 and GL(3,2).
So the formal treatment of the primitive affine groups of degree eight needs
no classification. In degrees 16 and 27 the formal proof uses the
translation subgroup and linear algebra instead. It also proves the
classification of the transitive groups of degree eight. Optional
interfaces to the group libraries, with their stored witnesses, have their
own completeness statements. The
[commands for these certificates](../computations/README.md#subgroups-of-gl32)
produce words that the Lean kernel checks; running them does not by itself
prove that the list is complete.

## Normal subgroups of 2-groups

[`BinaryNormalFTheorem57Proof`](../formal/SymmetricSubgroupAsymptotics/BinaryNormalFTheorem57Proof.lean)
proves Theorem 5.7 of Roney-Dougal and Tracey, on quotients of transitive
2-groups by normal subgroups, with no hypotheses. After the reduction by
excess the remaining cases have degree 4, 8, 16 or 32. In degree 32 the
proof bounds the orders of the relevant subgroups using explicit
coordinates on the layers of a normal series. Where these bounds do not
suffice it constructs proper normal subgroups from invariant subspaces, and
it shows from explicit commutator identities that the relevant cohomology
class vanishes, without assuming that either extension splits. These are
Lean proofs; they are not inferred from the output of the witness
programs.
