module

public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16FinalFibrePointAssembly
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16FinalFibreAssembly

@[expose] public section

/-!
# Ambient embedding assembly for the direct S16 fibre reflection

This is the carrier-sector copy of `BinaryS16FinalFibreAssembly`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16FinalFibreAssembly`.

The native literal point square is already compiled in the imported module.
This module combines it with local carrier-action naturality and exposes the
single ambient embedding square used by indexed source reflection.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16FinalFibreAssembly

open SymmetricSubgroupAsymptotics.BinaryS16FinalFibreAssembly hiding Actual ambientEmbedding_natural

open SymmetricSubgroupAsymptotics
open BinaryCarrierActualDecoratedProducer
open BinaryCarrierFusionEmbeddingFormula
open BinaryCarrierIndexedKernelReflection
open BinaryCarrierOriginalLabelEmbedding
open BinaryCarrierWordClosure
open SymmetricSubgroupAsymptotics.BinaryS16DirectPhysicalEncoding hiding Actual ReflectsPhysicalKey ReflectsTargetSubgroup actual_ext blocks keyFibre_subsingleton_of_physicalKey_injective keyFibre_subsingleton_of_reflection keyFibre_subsingleton_of_targetSubgroup_reflection physicalEncodingOfPhysicalKeyInjective physicalEncodingOfReflection physicalEncodingOfTargetSubgroupReflection physicalKey physicalKey_injective_of_reflection physicalKey_injective_of_targetSubgroup_reflection positiveResidual_card_le_packed_sum_of_reflection positiveResidual_card_le_packed_sum_of_targetSubgroup_reflection rawBlocks reflectsPhysicalKey_of_reflectsTargetSubgroup residual_card_le_critical_add_packed_sum_of_reflection residual_card_le_critical_add_packed_sum_of_targetSubgroup_reflection targetSubgroup
open S16DirectPhysicalEncoding
open SymmetricSubgroupAsymptotics.BinaryS16DirectPhysicalTarget hiding Actual ambientEmbedding_wordPointChart blocks fixedLiteralPointChart hasNoncritical oldSupport_eq oldSupport_pos parameter_eq rawTarget residualSector retention slot subgroup target wordLiteralPointChart wordLiteralPointChart_eq wordLiteralPointChart_trans_parameterCast wordParameterCast wordPointChart wordSource
open S16DirectPhysicalTarget
open SymmetricSubgroupAsymptotics.BinaryS16FinalFibreReflection hiding Actual actionEquiv canonicalFlatSource_eq_of_wordSource_eq eI leftSlot literalAction_natural properSlotEq rightSlot routedCarrierEquiv routedDisplayedPointEquiv routedLiteralPointEquiv routedNaturalizer routedSourceEquiv routedSourceEquiv_eq_of_proper
open S16FinalFibreReflection
open SymmetricSubgroupAsymptotics.BinaryS16FinalFibrePointAssembly hiding Actual wordAmbientPointEquiv_eq wordLiteralPointChart_natural
open S16FinalFibrePointAssembly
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

/-- The two faithful raw ambient embeddings commute with simultaneous
carrier transport. -/
theorem ambientEmbedding_natural :
    (wordAmbientPointEquiv (H := H) (K := K) C).permCongrHom.toMonoidHom.comp
        (ambientEmbedding (slot C H) (wordPointChart C H)) =
      (ambientEmbedding (slot C K) (wordPointChart C K)).comp
        (indexedProductEquiv
          (U₁ := fun q => carriers (slot C H) q)
          (U₂ := fun q => carriers (slot C K) q)
          (eI C hblocks htarget)
          (routedCarrierEquiv C hblocks htarget)).toMonoidHom := by
  let d := (wordAmbientPointEquiv (H := H) (K := K) C).permCongrHom.toMonoidHom
  let lH := (wordLiteralPointChart C H).permCongrHom.toMonoidHom
  let lK := (wordLiteralPointChart C K).permCongrHom.toMonoidHom
  let r := (routedLiteralPointEquiv C hblocks htarget).permCongrHom.toMonoidHom
  let aH := literalAction (slot C H)
  let aK := literalAction (slot C K)
  let eP := (indexedProductEquiv
    (U₁ := fun q => carriers (slot C H) q)
    (U₂ := fun q => carriers (slot C K) q)
    (eI C hblocks htarget)
    (routedCarrierEquiv C hblocks htarget)).toMonoidHom
  have hambH : ambientEmbedding (slot C H) (wordPointChart C H) =
      lH.comp aH := ambientEmbedding_wordPointChart C H
  have hambK : ambientEmbedding (slot C K) (wordPointChart C K) =
      lK.comp aK := ambientEmbedding_wordPointChart C K
  have hpoint : d.comp lH = lK.comp r :=
    permCongrHom_comp_of_trans_eq
      (wordLiteralPointChart C H) (wordLiteralPointChart C K)
      (routedLiteralPointEquiv C hblocks htarget)
      (wordAmbientPointEquiv (H := H) (K := K) C)
      (wordLiteralPointChart_natural C hblocks htarget)
  have haction : r.comp aH = aK.comp eP := by
    apply MonoidHom.ext
    intro p
    exact literalAction_natural C hblocks htarget p
  calc
    d.comp (ambientEmbedding (slot C H) (wordPointChart C H)) =
        d.comp (lH.comp aH) := congrArg d.comp hambH
    _ = (d.comp lH).comp aH := rfl
    _ = (lK.comp r).comp aH := congrArg (fun f => f.comp aH) hpoint
    _ = lK.comp (r.comp aH) := rfl
    _ = lK.comp (aK.comp eP) := congrArg (lK.comp) haction
    _ = (lK.comp aK).comp eP := rfl
    _ = (ambientEmbedding (slot C K) (wordPointChart C K)).comp eP :=
      congrArg (fun f => f.comp eP) hambK.symm

end Matched

end SymmetricSubgroupAsymptotics.OrderMoments.S16FinalFibreAssembly

end
