import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGCatalogueWithNativeGTwoFFour
import SymmetricSubgroupAsymptotics.SimpleGroups.ExtendedCatalogueSufficientSimpleIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.CFSGNativeGTwoFFourConsumerInstallers

/-! The unchanged numerical21 callback applies only to its original old
model tags; actual native G2/F4 supply their packets internally. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueSufficientSimpleIndex
open PrimitiveSocleRawStructure CFSGReduction

variable (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
    ¬IsMulCommutative i.Model → RemainingSufficientSimpleIndexAfterMathieuTwentyFourComplete i →
      ModelBoundsAfterMathieuTwentyFourIndexSquare i)

include remaining in
theorem sufficientSimpleIndexBounds
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) : SufficientSimpleIndexBounds := by
  intro G _ _ _ hn ell hell
  obtain ⟨i,e⟩ := CFSGCatalogueWithNativeGTwoFFour.modelWitness hclass G hn
  cases i with
  | inl old =>
    cases old with
    | inl i =>
      let e0 : G ≃* i.val.Model := e
      letI : Finite i.val.Model := Finite.of_equiv G e0.toEquiv
      letI : IsSimpleGroup i.val.Model := e0.symm.isSimpleGroup
      have hnon : ¬IsMulCommutative i.val.Model :=
        fun hc => hn ((isMulCommutative_congr e0).mpr hc)
      exact sufficientSimpleIndexBounds_of_mulEquiv e0
        (OldNonMonsterPrimitiveOrdinary.model_packet
          (ExtendedCatalogueSufficientSimpleIndex.retained_callback remaining) i.val hnon) ell hell
    | inr u =>
      let e0 : G ≃* ActualRawMonsterOneFactorOrdinary.Raw.Derived := e
      letI : Finite ActualRawMonsterOneFactorOrdinary.Raw.Derived := Finite.of_equiv G e0.toEquiv
      letI : IsSimpleGroup ActualRawMonsterOneFactorOrdinary.Raw.Derived := e0.symm.isSimpleGroup
      have hnon : ¬IsMulCommutative ActualRawMonsterOneFactorOrdinary.Raw.Derived :=
        fun hc => hn ((isMulCommutative_congr e0).mpr hc)
      exact sufficientSimpleIndexBounds_of_mulEquiv e0
        (ActualRawMonsterSimpleIndex.sufficientSimpleIndexBounds hnon) ell hell
  | inr j =>
    letI : IsSimpleGroup (CFSGNativeGTwoFFourConsumerInstallers.Model j) := e.symm.isSimpleGroup
    exact sufficientSimpleIndexBounds_of_mulEquiv e
      (CFSGNativeGTwoFFourConsumerInstallers.sufficient_index j) ell hell

end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueSufficientSimpleIndex
