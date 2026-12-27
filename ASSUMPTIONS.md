# Mathematical inputs and computational evidence

Read with the [mathematical statements](SPEC.md) and the
[register of published results](provenance/LITERATURE.md).

## The Lean proof

[`Erdos1162Unconditional.lean`](formal/SymmetricSubgroupAsymptotics/Erdos1162Unconditional.lean)
proves every main result of the paper without hypotheses:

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
- `card_not_isPGroup_two_or_inversionSemidirect_le`: all but an O(2^(-cn))
  fraction of the subgroups of S_n are 2-groups or semidirect products A ⋊ P
  of a normal subgroup A of order 3 and a 2-group P, in which some element of
  P inverts A.
- `nilpotent_probability_odd`: for odd n, a subgroup of S_n is nilpotent with
  probability 6 (48n)^(-1/4) (1 + O(n^(-1/4))).
- `orderLogMean_even`, `orderLogMean_odd`: the mean of log_2|H| over the
  subgroups H of S_n is 3n/8 + sqrt(n/12) - (48n)^(1/4)/8 + g_n + O(n^(-1/4)),
  where g_n = -2/3 for even n and g_n = log_2(3) - 31/24 for odd n.
- `orderLogVariance`: the variance of log_2|H| is sqrt(n/12) + O(n^(1/4)).
- `orderLogLimitLaw`: (log_2|H| - E[log_2|H|]) / (n/12)^(1/4), for a uniform
  random subgroup H of S_n, converges in distribution to a standard normal
  variable.
- `orderMean`, `orderVariance`: the mean and the variance of |H|, up to a
  factor 1 + O(n^(-1/4)). With m = floor(n/2) and
  theta_z = sum over integers u of 2^(-(u+z)^2), the mean is
  (theta_(1/2)/theta_0)^((-1)^m) 2^((3m+1)/4)
  exp((7/sqrt(2) - 4) sqrt(m/6) + ((2^(-1/4) - 1)/2) (96m)^(1/4) - 17/24), and
  the variance is
  2^((3m+2)/2) exp((5/2) sqrt(m/6) + ((2^(-1/2) - 1)/2) (96m)^(1/4) - 35/16),
  times 3 * 2^(-1/4) and 9 * 2^(-1/2) respectively if n is odd.
- `orderVarianceLogRatio`: ln(Var(|H|)/E[|H|]^2) =
  (21/2 - 7 sqrt(2)) sqrt(n/12) + O(n^(1/4)).
- `card_not_isCentralFrattiniTwoGroup_le`: for even n, all but an O(2^(-cn))
  fraction of the subgroups H of S_n are 2-groups of exponent 4 and
  nilpotency class 2 whose derived subgroup, Frattini subgroup and center are
  equal, with |H| = 2^(d_2(H)) |Z(H)|. Here d_2(H) is the rank of the largest
  elementary abelian 2-group that is a quotient of H.
- `binaryQuotientRankMean_even`, `centerLogMean_even`: for even n, the mean of
  d_2(H) is n/4 + O(2^(-cn)), and the mean of log_2|Z(H)| is
  n/8 + sqrt(n/12) - (48n)^(1/4)/8 - 2/3 + O(n^(-1/4)).
- `logb_subgroupConjClassCount_ge`: S_n has at least
  2^(n^2/16 - (1/8) n log_2(n) - O(n)) conjugacy classes of subgroups.
- `subgroupConjClassCount_asymptotic`: with n = 2m or n = 2m + 1, the number of
  conjugacy classes of subgroups of S_n is (1 + O(2^(-cm))) G_m c~_m for even
  n and (1 + O(2^(-cm))) G_m (c~_m + c~_(m-1)) for odd n, where G_m is the
  finite sum of SPEC.md and c~_m is the coefficient of x^m in
  exp(x + 7x^2/6 + x^4/12).
- `logb_subgroupConjClassCount`: S_n has
  2^(n^2/16 - (1/8) n log_2(n) + O(n)) conjugacy classes of subgroups.
- `noncriticalClassCount_le`, `classCount_orbit_gt_eight_le`,
  `classCount_no_orbit_eight_le`, `classCount_not_isPGroup_two_le`,
  `classCount_not_isPGroup_two_or_nilpotent_le`,
  `classCount_not_isPGroup_two_or_isInversionSemidirect_le`,
  `classCount_not_isCentralFrattiniTwoGroup_le`: the bounds above, for
  conjugacy classes of subgroups in place of subgroups.
- `nilpotent_classProbability_odd`: for odd n, a subgroup G of S_n in a
  uniform random conjugacy class is nilpotent with probability
  (3n/2)^(-1/4) (1 + O(n^(-1/4))).
- `classOrderLogMean_even`, `classOrderLogMean_odd`, `classOrderLogVariance`,
  `classOrderLogLimitLaw`: the mean of log_2|G| is
  3n/8 + (5/4) sqrt(n/6) - (3n/2)^(1/4)/4 + h_n + O(n^(-1/4)), where
  h_n = -35/24 for even n and h_n = log_2(3) - 25/12 for odd n, its variance
  is (7/8) sqrt(n/6) + O(n^(1/4)), and
  (log_2|G| - E[log_2|G|]) / (49n/384)^(1/4) converges in distribution to a
  standard normal variable.
- `classOrderMean`, `classOrderVariance`, `classOrderVarianceLogRatio`: the
  mean and the variance of |G| up to a factor 1 + O(n^(-1/4)), and
  ln(Var(|G|)/E[|G|]^2) = (39 sqrt(2)/4 - 13) sqrt(n/12) + O(n^(1/4)).
- `classBinaryQuotientRankMean_even`, `classCenterLogMean_even`: for even n,
  the mean of d_2(G) is n/4 + O(2^(-cn)), and the mean of log_2|Z(G)| is
  n/8 + (5/4) sqrt(n/6) - (3n/2)^(1/4)/4 - 35/24 + O(n^(-1/4)).
- `erdos_1162`: Erdős problem 1162, in the statement of formal-conjectures.

They depend on the axioms `propext`, `Classical.choice`, and `Quot.sound`
only. Their proofs apply theorems of
[`Erdos1162.lean`](formal/SymmetricSubgroupAsymptotics/Erdos1162.lean), and of
the `Classification` files of `OrderMoments` and `ConjugacyClasses`, to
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
(`noncriticalSubgroupCount_le_of_T1`). The four structure bounds follow from
it too (`card_not_le_of_T1`), because every critical subgroup has all orbits
of length at most 8, is a 2-group when n is even, and is a 2-group or has a
nilpotent normal subgroup of index 2 when n is odd
([`CriticalSubgroupStructure.lean`](formal/SymmetricSubgroupAsymptotics/GroupTheory/CriticalSubgroupStructure.lean)).
A critical subgroup that is not a 2-group has an orbit of length 3, on which
it acts as S_3. Its elements that act evenly on this orbit and trivially on
the other orbits form a normal subgroup A of order 3. The Schur–Zassenhaus
theorem gives a complement P, a 2-group, and an element of P that acts oddly
on the orbit inverts A. Such a semidirect product is not nilpotent
(`IsInversionSemidirect.not_isNilpotent`, in
[`OddCriticalStructure.lean`](formal/SymmetricSubgroupAsymptotics/GroupTheory/OddCriticalStructure.lean)).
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

The statistics of log_2|H| and the structure for even n follow from T1 too.
In the model of a random subgroup of S_n, where n = 2R or 2R + 1, a profile is
chosen with probability proportional to its weight, and a subspace W of F_2^R
uniformly. For even n the model order is 2^(t + dim W), where t = d8 + e8. If
|g| <= B on [1, n!], the mean of g(|H|) over the subgroups H of S_n is the
model mean of g up to O(B 2^(-cn))
([`OrderTransfer.lean`](formal/SymmetricSubgroupAsymptotics/GroupTheory/OrderTransfer.lean)).
For even n the same holds for every isomorphism invariant bounded by B
([`InvariantTransfer.lean`](formal/SymmetricSubgroupAsymptotics/GroupTheory/InvariantTransfer.lean)).
The saddle point of SPEC.md, Section 3, gives the mean, the variance and the
limit law of t, and so those of log_2|H|
([`OrderStatistics.lean`](formal/SymmetricSubgroupAsymptotics/GroupTheory/OrderStatistics.lean),
[`OrderLimitLaw.lean`](formal/SymmetricSubgroupAsymptotics/GroupTheory/OrderLimitLaw.lean)).
For even n the model subgroup has the stated structure, with d_2 = dim W,
except for a set of subspaces of proportion O(2^(-cR))
([`CriticalStructureExceptions.lean`](formal/SymmetricSubgroupAsymptotics/Counting/CriticalStructureExceptions.lean),
[`StructureStatistics.lean`](formal/SymmetricSubgroupAsymptotics/GroupTheory/StructureStatistics.lean)).

The mean and the variance of |H|, and the results on conjugacy classes,
follow from two weighted forms of T1. In the first, each subgroup H of S_n
counts |H|^s times. In the second, it counts |N(H)| |H|^s / n! times, where
N(H) is its normalizer in S_n. For s = 0 the second sum is the number of
conjugacy classes, since the class of H has n!/|N(H)| members. The
classification gives both forms, with relative error O(2^(-cn)), from the same
inputs as T1
([`ClassificationInputs.lean`](formal/SymmetricSubgroupAsymptotics/OrderMoments/ClassificationInputs.lean),
[`ClassificationOrderAsymptotic.lean`](formal/SymmetricSubgroupAsymptotics/OrderMoments/ClassificationOrderAsymptotic.lean),
[`ClassificationClassMoments.lean`](formal/SymmetricSubgroupAsymptotics/ConjugacyClasses/ClassificationClassMoments.lean)).
The mean and the variance of |H| come from the first form with s = 0, 1, 2,
and the saddle point gives them up to a factor 1 + O(n^(-1/4))
([`OrderMomentCorollary.lean`](formal/SymmetricSubgroupAsymptotics/OrderMoments/OrderMomentCorollary.lean)).
The second form with s = 0 gives the number of conjugacy classes
([`ClassificationClassAsymptotic.lean`](formal/SymmetricSubgroupAsymptotics/ConjugacyClasses/ClassificationClassAsymptotic.lean)),
and the class form of T1, from the same inputs, gives the results on a random
conjugacy class
([`ClassificationClassCorollaries.lean`](formal/SymmetricSubgroupAsymptotics/ConjugacyClasses/ClassificationClassCorollaries.lean),
[`ClassificationClassStatistics.lean`](formal/SymmetricSubgroupAsymptotics/ConjugacyClasses/ClassificationClassStatistics.lean)).
The constant theta_(1/2)/theta_0 in the mean of |H| is within 3 * 10^(-6) of 1
([`ThetaRatio.lean`](formal/SymmetricSubgroupAsymptotics/OrderMoments/ThetaRatio.lean)), which needs no
hypothesis.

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
