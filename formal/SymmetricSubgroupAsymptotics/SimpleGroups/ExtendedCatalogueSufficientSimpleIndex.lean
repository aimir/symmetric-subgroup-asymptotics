import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGCatalogueWithAxiomMonster
import SymmetricSubgroupAsymptotics.SimpleGroups.ActualRawMonsterSimpleIndex
import SymmetricSubgroupAsymptotics.GroupTheory.OldNonMonsterPrimitiveOrdinary
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGSevenTargetsMathieuTwentyFourComplete

/-! Internal actual-classifier installation of the sufficient index packet.
The retained numerical21 callback is unchanged, but is never applied to the
new raw Monster. That branch supplies its actual subgroup-index square and
outer budget internally. No new public classification hypothesis is added.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.ExtendedCatalogueSufficientSimpleIndex
open PrimitiveSocleRawStructure CFSGReduction

variable (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
    ¬IsMulCommutative i.Model → RemainingSufficientSimpleIndexAfterMathieuTwentyFourComplete i →
      ModelBoundsAfterMathieuTwentyFourIndexSquare i)

include remaining in
/-- Only the existing callback-lifting chain; no classification is used. -/
theorem retained_callback (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingSufficientSimpleIndexAfterReeFFourOuter i) :
    ModelBoundsAfterReeFFourIndexSquare i := by
  have h24 := simpleIndex_callback_after_Mathieu24_complete remaining
  have h23 := simpleIndex_callback_after_Mathieu23_complete h24
  have h22 := simpleIndex_callback_after_Mathieu22_complete h23
  have h12 := simpleIndex_callback_after_Mathieu12_complete h22
  have h24square := simpleIndex_callback_after_Mathieu24_square h12
  have h23square := simpleIndex_callback_after_Mathieu23_square h24square
  have h12square := simpleIndex_callback_after_Mathieu12_square h23square
  have h11 := simpleIndex_callback_after_Mathieu11_complete h12square
  have h11square := simpleIndex_callback_after_Mathieu11_square h11
  have h22square := simpleIndex_callback_after_Mathieu22_square h11square
  exact modelBoundsAfterReeFFourSquare_of_after_Tits_square i hn
    (simpleIndex_callback_after_Tits h22square i hn hi)

include remaining in
theorem sufficientSimpleIndexBounds
    (hclass : CFSGCatalogueWithAxiomMonster.Classification) : SufficientSimpleIndexBounds := by
  intro G _ _ _ hn ell hell
  obtain ⟨i,e⟩ := CFSGCatalogueWithAxiomMonster.modelWitness hclass G
  cases i with
  | inl i =>
    let e0 : G ≃* i.val.Model := e
    letI : Finite i.val.Model := Finite.of_equiv G e0.toEquiv
    letI : IsSimpleGroup i.val.Model := e0.symm.isSimpleGroup
    have hnon : ¬IsMulCommutative i.val.Model :=
      fun hc => hn ((isMulCommutative_congr e0).mpr hc)
    exact sufficientSimpleIndexBounds_of_mulEquiv e0
      (OldNonMonsterPrimitiveOrdinary.model_packet (retained_callback remaining) i.val hnon) ell hell
  | inr u =>
    let e0 : G ≃* ActualRawMonsterOneFactorOrdinary.Raw.Derived := e
    letI : Finite ActualRawMonsterOneFactorOrdinary.Raw.Derived := Finite.of_equiv G e0.toEquiv
    letI : IsSimpleGroup ActualRawMonsterOneFactorOrdinary.Raw.Derived := e0.symm.isSimpleGroup
    have hnon : ¬IsMulCommutative ActualRawMonsterOneFactorOrdinary.Raw.Derived :=
      fun hc => hn ((isMulCommutative_congr e0).mpr hc)
    exact sufficientSimpleIndexBounds_of_mulEquiv e0
      (ActualRawMonsterSimpleIndex.sufficientSimpleIndexBounds hnon) ell hell

end SymmetricSubgroupAsymptotics.ExtendedCatalogueSufficientSimpleIndex
