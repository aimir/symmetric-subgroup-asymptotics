module

public import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineCoarseOrdinaryComplete
public import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleRawONanScottProof
public import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleSmallMultipleStrictOrdinary
public import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSoclePairFamiliesCompleteOrdinary
public import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.CFSGExceptionalThirtyTwoProperIndex
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.TwistedD.CFSGTwistedDPointRadicalIndex
public import SymmetricSubgroupAsymptotics.Primitive.SimpleModelMinimumIndexDegreeTransport
public import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleTwistedDAllDegreeOrdinary
public import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.CFSGUnitaryBinaryRankThreeFrattiniHead
public import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.CFSGUnitaryCoprimeOuterCardinality
public import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleFFourAllDegreeOrdinary
public import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleGTwoAllDegreeOrdinary
public import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleTrialityAllDegreeOrdinary
public import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleReeGTwoAllDegreeOrdinary
public import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleReeFFourAllDegreeOrdinary
public import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleUnitaryCompleteOrdinary
public import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.OriginalAffineArbitraryTopOrdinaryStep
public import SymmetricSubgroupAsymptotics.Primitive.OriginalNonaffinePairFamiliesAllDegreeOrdinaryStep
public import SymmetricSubgroupAsymptotics.Primitive.OriginalNonaffineSmallUnitaryBlockOrdinaryStep
public import SymmetricSubgroupAsymptotics.Primitive.OriginalNonaffineUnitaryBlockOrdinaryStep
public import Mathlib.Data.Nat.Find

@[expose] public section

/-! A global ordinary-generator residual without an induction callback.
Any failed coarse transitive bound has a least-degree ACTUAL transitive
permutation counterexample. Smaller transitive degrees then satisfy the
bound by minimality, and the checked reduction retains literal original
primitive/block Tits-sporadic data. This disjunction does not assert the
remaining finite-model bounds or the complete Tracey theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.TraceyOrdinaryGlobalFiniteModelCounterexample
open TraceyStrictlySmallerTransitiveActions

theorem exists_minimal_counterexample
    (n : ℕ) (hn : 2 ≤ n) (J : Subgroup (Equiv.Perm (Fin n)))
    (ht : MulAction.IsPretransitive J (Fin n))
    (hbad : traceyPermutationGeneratorCeiling n < MarkedC4.genRank J) :
    ∃ m : ℕ, m ≤ n ∧ 2 ≤ m ∧ ∃ H : Subgroup (Equiv.Perm (Fin m)),
      MulAction.IsPretransitive H (Fin m) ∧
      traceyPermutationGeneratorCeiling m < MarkedC4.genRank H ∧
      SmallerTransitiveRankBound m := by
  let P : ℕ → Prop := fun j => 2 ≤ j ∧
    ∃ H : Subgroup (Equiv.Perm (Fin j)), MulAction.IsPretransitive H (Fin j) ∧
      traceyPermutationGeneratorCeiling j < MarkedC4.genRank H
  have hex : ∃ j, P j := ⟨n,hn,J,ht,hbad⟩
  let m := Nat.find hex
  obtain ⟨hm,H,hHtrans,hHbad⟩ := Nat.find_spec hex
  refine ⟨m,Nat.find_min' hex ⟨hn,J,ht,hbad⟩,hm,H,hHtrans,hHbad,?_⟩
  intro k hk K hk2 hKtrans
  by_contra hK
  exact Nat.find_min hex hk ⟨hk2,K,hKtrans,lt_of_not_ge hK⟩

end SymmetricSubgroupAsymptotics.TraceyOrdinaryGlobalFiniteModelCounterexample
