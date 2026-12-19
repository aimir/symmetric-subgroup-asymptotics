# Mathematical inputs and computational evidence

Read with the [mathematical statements](SPEC.md) and the
[register of published results](provenance/LITERATURE.md).

## The Lean proof

[`Erdos1162Unconditional.lean`](formal/SymmetricSubgroupAsymptotics/Erdos1162Unconditional.lean)
proves the main theorems without hypotheses:

- `allTargets`: T1, T2 and T3 of [SPEC.md](SPEC.md).
- `noncriticalSubgroupCount_le`: all but an O(2^(-cn)) fraction of the
  subgroups of S_n are critical.
- `logb_subgroupCount`: log_2(s_n) = n^2/16 + (7/8) n log_2(n) + O(n).
- `card_orbit_gt_eight_le`: all but an O(2^(-cn)) fraction of the subgroups
  of S_n have all orbits of length at most 8.
- `card_no_orbit_eight_le`: all but an O(2^(-cn)) fraction of the subgroups
  of S_n have an orbit of length 8.
- `card_not_isPGroup_two_le`: for even n, all but an O(2^(-cn)) fraction of
  the subgroups of S_n are 2-groups.
- `card_not_isPGroup_two_or_nilpotent_le`: all but an O(2^(-cn)) fraction of
  the subgroups of S_n are 2-groups or have a nilpotent normal subgroup of
  index 2.
- `nilpotent_probability_odd`: for odd n, a subgroup of S_n is nilpotent with
  probability 6 (48n)^(-1/4) (1 + O(n^(-1/4))).
- `logb_subgroupConjClassCount_ge`: S_n has at least
  2^(n^2/16 - (1/8) n log_2(n) - O(n)) conjugacy classes of subgroups.
- `erdos_1162`: Erdős problem 1162, in the statement of formal-conjectures.

They depend on the axioms `propext`, `Classical.choice`, and `Quot.sound`
only. Their proofs apply theorems of
[`Erdos1162.lean`](formal/SymmetricSubgroupAsymptotics/Erdos1162.lean) to
AxiomMath's proof of the classification of finite simple groups,
`CFSGComparator.classification`. There `T1_of_cfsg` proves T1 from the
classification as TauCeti states it, and the other theorems follow from T1.
AxiomMath's `comparator.json` permits the same three axioms for its proof. The
count of critical subgroups, `criticalSubgroupCount_relative_error` in
[`AlmostAllSubgroupsCritical.lean`](formal/SymmetricSubgroupAsymptotics/GroupTheory/AlmostAllSubgroupsCritical.lean),
needs no hypothesis at all.

Every published result that the argument uses is therefore proved in Lean,
either in this repository or in Mathlib, TauCeti or AxiomMath's formalization.
None of them is a hypothesis. Code taken from other projects is listed, with
its license, in
[`External/NOTICE`](formal/SymmetricSubgroupAsymptotics/External/NOTICE).

What remains to be trusted is Lean's kernel, the three axioms, and the
statements. [`Erdos1162Statement.lean`](formal/SymmetricSubgroupAsymptotics/Erdos1162Statement.lean)
copies the definition of the subgroup count from formal-conjectures, and its
answer is the explicit benchmark `M_n` of [SPEC.md](SPEC.md), Section 3.
[`Statements.lean`](formal/SymmetricSubgroupAsymptotics/Statements.lean)
states T1, T2 and T3. `IsCriticalSubgroup`, in
[`OrdinaryRemainderAssembly.lean`](formal/SymmetricSubgroupAsymptotics/GroupTheory/OrdinaryRemainderAssembly.lean),
defines the critical subgroups through the families of
[`CriticalFamilyAsymptotic.lean`](formal/SymmetricSubgroupAsymptotics/Counting/CriticalFamilyAsymptotic.lean).

T2 and T3 follow from T1 (`allTargets_iff_T1`). So do the Erdős statement
(`Erdos1162.erdos_1162_of_T1`) and the bound for the noncritical subgroups
(`noncriticalSubgroupCount_le_of_T1`). The three structure bounds follow from
it too (`card_not_le_of_T1`), because every critical subgroup has all orbits
of length at most 8, is a 2-group when n is even, and is a 2-group or has a
nilpotent normal subgroup of index 2 when n is odd
([`CriticalSubgroupStructure.lean`](formal/SymmetricSubgroupAsymptotics/GroupTheory/CriticalSubgroupStructure.lean)).
The orbit of length 8 and the probability of being nilpotent follow from T1
and counts of critical subgroups. The critical subgroups with no orbit of
length 8 number O(2^(-n/96)) L_n (`card_critical_no_orbit_eight_le`, in
[`OrbitOfLengthEight.lean`](formal/SymmetricSubgroupAsymptotics/GroupTheory/OrbitOfLengthEight.lean)).
For odd n = 2R+1, a critical subgroup is nilpotent exactly when it has a fixed
point. Up to O(2^(-R/32)), these are the fraction c_R/(c_R + c_(R-1)/6) of the
critical subgroups, and the saddle point of SPEC.md, Section 3, gives
c_(R-1)/c_R = (48n)^(1/4) + O(1)
([`OddNilpotentProbability.lean`](formal/SymmetricSubgroupAsymptotics/GroupTheory/OddNilpotentProbability.lean)).
The formula for log_2(s_n) follows from T3 (`logb_subgroupCount_of_T3`), and
so does the bound for the conjugacy classes, since each class has at most n!
subgroups (`logb_subgroupConjClassCount_ge_of_T3`).

The [Lean proof](formal/README.md) says how to build the whole proof, together
with AxiomMath's, and how it is checked.

## The manuscript

The manuscript proves the theorem from the published results in the register,
including the classification of finite simple groups, so the argument is not
free of the classification. The capacity, fusion, mixed-family, transport and
exhaustion statements are parts of the argument, proved in the manuscript, not
external inputs. Binary action coverage, nonbinary transitive classification
and primitive classification have distinct scopes.

Every application of an external bound retains its actual group action,
faithful degree, normality and coefficient-field hypotheses. An abstract
quotient need not inherit the faithful permutation degree of its source. The
register distinguishes journal articles from public preprints and states the
precise attribution where a result is quoted through another paper.

## Finite witnesses and coverage

Three mathematical assertions have different meanings:

1. Local soundness: acceptance of the serialized permutations, maps and
   inequalities implies the stated property of that finite witness.
2. Coverage: every action and normal subgroup in the theorem's quantified
   domain is represented, with valid transport under permutation conjugacy.
3. Evaluation: a specified checker accepts the particular supplied data.

The Lean proof checks all three for every finite certificate it uses, with
coverage proved in Lean. The GAP and Python checks in
[computations](computations/README.md) are evidence about the supplied
witnesses, for the manuscript. A PASS message, file digest or collection of
correct examples does not establish coverage or a formal theorem. An action
catalogue's completeness also does not by itself establish the completeness of
a normal-subgroup enumeration.

The complete binary-menu checker supplies explicit evidence for both coverage
claims: all transitive index-two kernels from Sylow wreath roots and all
central-involution extensions from the trivial normal subgroup. The
mathematical closure arguments are in the
[binary schema](certificates/schema/binary_menu.md). Its verifier uses literal
permutations and GAP algorithms, without catalogue queries or
`NormalSubgroups`.

The other finite packages specify their own completeness evidence in the
[certificate inventory](certificates/README.md). Nonbinary normal menus use
class-normal joins, and pair-top and four-block menus use intersections of
actual irreducible kernels. The primitive/rank checker and the small local
groups of the affine-nine constructor instead use GAP's normal-subgroup
algorithm for those lists. Constructive block coverage and catalogue-based
coverage are kept distinct. Exact cyclotomic characters, conjugacy,
presentations and normalizers remain GAP computations.

For the four exceptional charts, the data retain maps alpha:U->Q and beta:P->Q
onto the same specified quotient, with exact kernels and unchanged physical
degree. The degree-16 image is the actual proper subgroup P<C4 x D8^3, and
replacing it by the full direct product changes the joint relations.
Simultaneous full-preimage transport keeps all correlated outside coordinates.
Its general weighted estimate is distinct from a finite inverse check.

A supplied set of normalizer generators proves only a lower bound for the
normalizer order unless completeness is separately established. Exact action
weights use the normalizer in the original symmetric group, not an abstract
automorphism-group order. The binary menu retains full symmetric normalizers
for every action node, and the checker computes their equality with GAP's
normalizer algorithm. The separately pinned base alphabet fixes the actual
carrier colours, rather than allowing substitution of any actions satisfying
the same numerical budgets.
