module

public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16FixedLiteralNaturality
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16FinalFibrePointAssembly

@[expose] public section

/-!
# Native point assembly for the direct S16 fibre reflection

This is the carrier-sector copy of `BinaryS16FinalFibrePointAssembly`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16FinalFibrePointAssembly`.

The imported theorem assembles every routed literal cell on the fixed source
labels.  This module cancels the two exact parameter casts and supplies the
native point square used by the ambient embedding.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16FinalFibrePointAssembly

open SymmetricSubgroupAsymptotics.BinaryS16FinalFibrePointAssembly hiding Actual wordAmbientPointEquiv_eq wordLiteralPointChart_natural

/-- Two opaque native charts commute whenever both return to a common fixed
chart and the fixed charts commute. -/
private theorem transportSquareOfFixed
    {A B X Y Z : Type*}
    (r : A ≃ B) (wA : A ≃ Y) (wB : B ≃ Z)
    (fA : A ≃ X) (fB : B ≃ X)
    (pA : Y ≃ X) (pB : Z ≃ X) (d : Y ≃ Z)
    (hwA : wA.trans pA = fA) (hwB : wB.trans pB = fB)
    (hr : r.trans fB = fA) (hd : pA.trans pB.symm = d) :
    wA.trans d = r.trans wB := by
  apply Equiv.ext
  intro x
  apply pB.injective
  have hdx := Equiv.congr_fun hd (wA x)
  have hAx := Equiv.congr_fun hwA x
  have hBx := Equiv.congr_fun hwB (r x)
  have hrx := Equiv.congr_fun hr x
  simp only [Equiv.trans_apply] at hdx hAx hBx hrx ⊢
  calc
    pB (d (wA x)) = pA (wA x) := by rw [← hdx, pB.apply_symm_apply]
    _ = fA x := hAx
    _ = fB (r x) := hrx.symm
    _ = pB (wB (r x)) := hBx.symm

open SymmetricSubgroupAsymptotics
open BinaryCarrierActualDecoratedProducer
open BinaryCarrierFusionEmbeddingFormula
open BinaryCarrierWordClosure
open SymmetricSubgroupAsymptotics.BinaryS16DirectPhysicalEncoding hiding Actual ReflectsPhysicalKey ReflectsTargetSubgroup actual_ext blocks keyFibre_subsingleton_of_physicalKey_injective keyFibre_subsingleton_of_reflection keyFibre_subsingleton_of_targetSubgroup_reflection physicalEncodingOfPhysicalKeyInjective physicalEncodingOfReflection physicalEncodingOfTargetSubgroupReflection physicalKey physicalKey_injective_of_reflection physicalKey_injective_of_targetSubgroup_reflection positiveResidual_card_le_packed_sum_of_reflection positiveResidual_card_le_packed_sum_of_targetSubgroup_reflection rawBlocks reflectsPhysicalKey_of_reflectsTargetSubgroup residual_card_le_critical_add_packed_sum_of_reflection residual_card_le_critical_add_packed_sum_of_targetSubgroup_reflection targetSubgroup
open S16DirectPhysicalEncoding
open SymmetricSubgroupAsymptotics.BinaryS16DirectPhysicalTarget hiding Actual ambientEmbedding_wordPointChart blocks fixedLiteralPointChart hasNoncritical oldSupport_eq oldSupport_pos parameter_eq rawTarget residualSector retention slot subgroup target wordLiteralPointChart wordLiteralPointChart_eq wordLiteralPointChart_trans_parameterCast wordParameterCast wordPointChart wordSource
open S16DirectPhysicalTarget
open SymmetricSubgroupAsymptotics.BinaryS16FinalFibreReflection hiding Actual actionEquiv canonicalFlatSource_eq_of_wordSource_eq eI leftSlot literalAction_natural properSlotEq rightSlot routedCarrierEquiv routedDisplayedPointEquiv routedLiteralPointEquiv routedNaturalizer routedSourceEquiv routedSourceEquiv_eq_of_proper
open S16FinalFibreReflection
open SymmetricSubgroupAsymptotics.BinaryS16FixedLiteralNaturality hiding Actual fixedLiteralPointChart fixedLiteralPointChart_natural parameterCast wordAmbientPointEquiv
open S16FixedLiteralNaturality
open SymmetricSubgroupAsymptotics.BinaryS16FusionNaturalPointChart hiding Occurrence assemble certificateSlotChart certificateSlotChartExact certificateSlotChartExact_c2 certificateSlotChartExact_carrier16 certificateSlotChartExact_carrier8 certificateSlotChartExact_cyclicFour certificateSlotChartExact_d8 certificateSlotChartExact_e8 certificateSlotChartExact_selected certificateSlotChartExact_v4 pointChart routeSlot routeSlot_eq_of_profile slotChart slotChart_trans_localChart_apply_c2 slotChart_trans_localChart_apply_cyclicFour slotChart_trans_localChart_apply_d8 slotChart_trans_localChart_apply_e8 slotChart_trans_localChart_apply_v4 slotChart_trans_localChart_eq_carrier16 slotChart_trans_localChart_eq_carrier8 slotChart_trans_localChart_eq_of_profile
open S16FusionNaturalPointChart
variable {N : ℕ} (C : BinaryS16DirectFixedSupportClosure.SupportIndex N)
abbrev Actual := S16DirectPhysicalTarget.Actual C

section Matched

variable {H K : Actual C}
variable (hblocks : S16DirectPhysicalEncoding.blocks C H =
  S16DirectPhysicalEncoding.blocks C K)
variable (htarget : targetSubgroup C H = targetSubgroup C K)

/-- Stable outer shape of the ambient parameter transport. -/
theorem wordAmbientPointEquiv_eq :
    wordAmbientPointEquiv (H := H) (K := K) C =
      (parameterCast C H).trans (parameterCast C K).symm := rfl

/-- The complete displayed-point assembly commutes with the raw ambient
cast.  This is the final fibre point square. -/
theorem wordLiteralPointChart_natural :
    (S16DirectPhysicalTarget.wordLiteralPointChart C H).trans
        (wordAmbientPointEquiv (H := H) (K := K) C) =
      (routedLiteralPointEquiv C hblocks htarget).trans
        (S16DirectPhysicalTarget.wordLiteralPointChart C K) := by
  exact transportSquareOfFixed
    (routedLiteralPointEquiv C hblocks htarget)
    (S16DirectPhysicalTarget.wordLiteralPointChart C H)
    (S16DirectPhysicalTarget.wordLiteralPointChart C K)
    (S16DirectPhysicalTarget.fixedLiteralPointChart C H)
    (S16DirectPhysicalTarget.fixedLiteralPointChart C K)
    (parameterCast C H) (parameterCast C K)
    (wordAmbientPointEquiv (H := H) (K := K) C)
    (S16DirectPhysicalTarget.wordLiteralPointChart_trans_parameterCast C H)
    (S16DirectPhysicalTarget.wordLiteralPointChart_trans_parameterCast C K)
    (S16FixedLiteralNaturality.fixedLiteralPointChart_natural
      C hblocks htarget)
    (wordAmbientPointEquiv_eq C)

end Matched

end SymmetricSubgroupAsymptotics.OrderMoments.S16FinalFibrePointAssembly

end
