import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.CFSGNativeGTwoFFourConsumerInstallers
import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleBoundedMultiplePairOrdinary

/-! Actual native G2/F4 coarse primitive consumers at EVERY degree and
factor count. The only induction input is the original strictly-smaller
transitive rank bound. F4(2) takes the separate rank-eight/order route. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeGTwoFFourPrimitiveOrdinary
open PrimitiveSocleRawStructure TraceyStrictlySmallerTransitiveActions
variable {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    [FaithfulSMul G X] [Nontrivial X] [MulAction.IsPreprimitive G X]
    (D : NonaffineData G X)

private theorem from_pair {M : Type} [Group M]
    (e : D.Simple ≃* M) (hpair : CFSGGeneration.TwoGenerated M)
    (hpacket : ∀ ell : ℕ, LeastProperIndex M ell →
      ell^2 < Nat.card M ∧ SufficientOuterOrderBudget ell (Nat.card (Outer M)))
    (hbelow : SmallerTransitiveRankBound (Nat.card X)) :
    MarkedC4.genRank G ≤ traceyPermutationGeneratorCeiling (Nat.card X) := by
  letI : Finite M := Finite.of_equiv D.Simple e.toEquiv
  by_cases hk : D.factorCount = 1
  · exact PrimitiveSocleSufficientPairAllDegreeOrdinary.genRank_le_ceiling D hk e hpair
      (fun ell hell => (hpacket ell hell).2)
  · obtain ⟨ell, hell⟩ := exists_leastProperIndex D.Simple
    have hp := CFSGReduction.sufficientSimpleIndexBounds_of_mulEquiv e hpacket ell hell
    have hs : MarkedC4.genRank D.Simple ≤ 2 := by
      rw [CoprimeNilpotentProductGenerators.genRank_mulEquiv e]
      obtain ⟨S,hS,hcard⟩ := hpair
      exact (MarkedC4.genRank_le hS).trans hcard
    exact PrimitiveSocleBoundedMultiplePairOrdinary.genRank_le_ceiling D ell hbelow hell
      (by have hh := D.factorCount_pos; omega) hp.1 hp.2 hs

theorem g2_genRank_le_ceiling (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.G2 q).Valid)
    (e : D.Simple ≃* TauCeti.ValidLieTypeIndex.Group ⟨.G2 q,hv⟩)
    (hbelow : SmallerTransitiveRankBound (Nat.card X)) :
    MarkedC4.genRank G ≤ traceyPermutationGeneratorCeiling (Nat.card X) := by
  letI : IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q,hv⟩) := e.symm.isSimpleGroup
  exact from_pair D e (TauCetiNativeGTwoTwoGeneration.twoGenerated q hv)
    (TauCetiNativeGTwoFFourLeastIndexSquare.g2_sufficient_index q hv) hbelow

theorem f4_genRank_le_ceiling (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.F4 q).Valid)
    (e : D.Simple ≃* TauCeti.ValidLieTypeIndex.Group ⟨.F4 q,hv⟩)
    (hbelow : SmallerTransitiveRankBound (Nat.card X)) :
    MarkedC4.genRank G ≤ traceyPermutationGeneratorCeiling (Nat.card X) := by
  by_cases hq : q.card = 2
  · exact TauCetiNativeFFourFieldTwoAllFactorCoarse.genRank_le_ceiling D q hv hq e
  · let d : TauCeti.ValidLieTypeIndex := ⟨.F4 q,hv⟩
    have hK : Nat.card d.fixedField = q.card :=
      d.card_fixedField.trans (TauCeti.LieTypeIndex.fieldOrder_F4 q)
    letI : Finite d.fixedField := Nat.finite_of_card_ne_zero (by
      rw [hK, TauCeti.PrimePower.card_def]
      exact pow_ne_zero _ q.prime_p.ne_zero)
    have h3 : 3 ≤ q.card := by
      have hh := Finite.one_lt_card (α := d.fixedField)
      omega
    letI : IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q,hv⟩) := e.symm.isSimpleGroup
    exact from_pair D e (TauCetiNativeFFourTwoGenerationExceptTwo.twoGenerated q hv h3)
      (TauCetiNativeGTwoFFourLeastIndexSquare.f4_sufficient_index q hv) hbelow

end SymmetricSubgroupAsymptotics.NativeGTwoFFourPrimitiveOrdinary
