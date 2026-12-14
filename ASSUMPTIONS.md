# Mathematical inputs and computational evidence

Read with the [mathematical statements](SPEC.md) and the
[register of published results](provenance/LITERATURE.md).

## The Lean proof

`SymmetricSubgroupAsymptotics.erdos_1162`, in
[`Erdos1162Unconditional.lean`](formal/SymmetricSubgroupAsymptotics/Erdos1162Unconditional.lean),
proves Erdős problem 1162, in the statement of formal-conjectures, without
hypotheses. It applies `erdos_1162_of_cfsg_alone`, in
[`Erdos1162.lean`](formal/SymmetricSubgroupAsymptotics/Erdos1162.lean), to
AxiomMath's proof of the classification of finite simple groups,
`CFSGComparator.classification`. The only hypothesis of
`erdos_1162_of_cfsg_alone` is the classification, stated as
`TauCeti.ClassificationStatement`, and it depends on the axioms `propext`,
`Classical.choice` and `Quot.sound` only. AxiomMath's `comparator.json`
permits the same three axioms for its proof.

Every published result that the argument uses is therefore proved in Lean,
either in this repository or in Mathlib, TauCeti or AxiomMath's formalization.
None of them is a hypothesis. Code taken from other projects is listed, with
its license, in
[`External/NOTICE`](formal/SymmetricSubgroupAsymptotics/External/NOTICE).

What remains to be trusted is Lean's kernel, the three axioms, and the
statement. [`Erdos1162Statement.lean`](formal/SymmetricSubgroupAsymptotics/Erdos1162Statement.lean)
copies the definition of the subgroup count from formal-conjectures, and its
answer is the explicit benchmark `M_n` of [SPEC.md](SPEC.md), Section 3.

[`Statements.lean`](formal/SymmetricSubgroupAsymptotics/Statements.lean)
states T1, T2 and T3. T2 and T3 follow from T1 (`allTargets_iff_T1`), and the
Erdős statement follows from T1 (`Erdos1162.erdos_1162_of_T1`). The proof of
`erdos_1162_of_cfsg_alone` proves T1 from the classification by
`T1_of_cfsg_and_four_inputs`, after proving its four other inputs. No separate
theorem states T1 from the classification alone.

`Erdos1162Unconditional.lean` imports the whole of AxiomMath's proof. The
[Lean proof](formal/README.md) says what was compiled and how that file was
checked.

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
