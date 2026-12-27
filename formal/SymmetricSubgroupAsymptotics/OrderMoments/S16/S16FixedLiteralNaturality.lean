module

public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16FinalFibreReflection
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16FixedLiteralNaturality

@[expose] public section

/-!
# Fixed-label literal naturality for the direct S16 fibre

This is the carrier-sector copy of `BinaryS16FixedLiteralNaturality`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16FixedLiteralNaturality`.

This module keeps the last numerical point casts separate from the finite
route analysis.  The imported module proves local naturality for every
quotient-identity and proper carrier cell and reconstructs the correlated
flat source.  Here those cells are assembled on the native word degree, the
two exact half-degree casts are cancelled, and the indexed word theorem is
applied.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16FixedLiteralNaturality

open SymmetricSubgroupAsymptotics.BinaryS16FixedLiteralNaturality hiding Actual fixedLiteralPointChart fixedLiteralPointChart_natural parameterCast wordAmbientPointEquiv

open SymmetricSubgroupAsymptotics
open BinaryCarrierActualDecoratedProducer
open BinaryCarrierCanonicalOrbitPhysicalEncoding
open BinaryCarrierFusionEmbeddingFormula
open BinaryCarrierIndexedAlignedWordReflection
open BinaryCarrierIndexedKernelReflection
open BinaryCarrierOriginalLabelEmbedding
open BinaryCarrierWordClosure
open SymmetricSubgroupAsymptotics.BinaryS16CommonSourceTransport hiding Actual FlatGroup LocalAction ProfilePoints canonicalFlatGroupEquiv canonicalFlatSource_transport_iff_subgroup_eq flatAction flatAction_apply flatAction_commutes flatAction_injective flatAction_intertwine flatGroupEquiv flatGroupEquiv_apply flatSource_eq_model_comap flatSource_transport_iff_subgroup_eq localActionEquiv localActionEquiv_apply_point model_le_flatAction_range model_map_profilePointEquiv_iff profilePointEquiv_apply profilePointEquiv_trans_chart
open S16CommonSourceTransport
open SymmetricSubgroupAsymptotics.BinaryS16DirectPhysicalEncoding hiding Actual ReflectsPhysicalKey ReflectsTargetSubgroup actual_ext blocks keyFibre_subsingleton_of_physicalKey_injective keyFibre_subsingleton_of_reflection keyFibre_subsingleton_of_targetSubgroup_reflection physicalEncodingOfPhysicalKeyInjective physicalEncodingOfReflection physicalEncodingOfTargetSubgroupReflection physicalKey physicalKey_injective_of_reflection physicalKey_injective_of_targetSubgroup_reflection positiveResidual_card_le_packed_sum_of_reflection positiveResidual_card_le_packed_sum_of_targetSubgroup_reflection rawBlocks reflectsPhysicalKey_of_reflectsTargetSubgroup residual_card_le_critical_add_packed_sum_of_reflection residual_card_le_critical_add_packed_sum_of_targetSubgroup_reflection targetSubgroup
open S16DirectPhysicalEncoding
open SymmetricSubgroupAsymptotics.BinaryS16DirectPhysicalTarget hiding Actual ambientEmbedding_wordPointChart blocks fixedLiteralPointChart hasNoncritical oldSupport_eq oldSupport_pos parameter_eq rawTarget residualSector retention slot subgroup target wordLiteralPointChart wordLiteralPointChart_eq wordLiteralPointChart_trans_parameterCast wordParameterCast wordPointChart wordSource
open S16DirectPhysicalTarget
open SymmetricSubgroupAsymptotics.BinaryS16FinalFibreReflection hiding Actual actionEquiv canonicalFlatSource_eq_of_wordSource_eq eI leftSlot literalAction_natural properSlotEq rightSlot routedCarrierEquiv routedDisplayedPointEquiv routedLiteralPointEquiv routedNaturalizer routedSourceEquiv routedSourceEquiv_eq_of_proper
open S16FinalFibreReflection
open SymmetricSubgroupAsymptotics.BinaryS16FusionNaturalPointChart hiding Occurrence assemble certificateSlotChart certificateSlotChartExact certificateSlotChartExact_c2 certificateSlotChartExact_carrier16 certificateSlotChartExact_carrier8 certificateSlotChartExact_cyclicFour certificateSlotChartExact_d8 certificateSlotChartExact_e8 certificateSlotChartExact_selected certificateSlotChartExact_v4 pointChart routeSlot routeSlot_eq_of_profile slotChart slotChart_trans_localChart_apply_c2 slotChart_trans_localChart_apply_cyclicFour slotChart_trans_localChart_apply_d8 slotChart_trans_localChart_apply_e8 slotChart_trans_localChart_apply_v4 slotChart_trans_localChart_eq_carrier16 slotChart_trans_localChart_eq_carrier8 slotChart_trans_localChart_eq_of_profile
open S16FusionNaturalPointChart
open SymmetricSubgroupAsymptotics.BinaryS16JointOrbitData hiding AxisRouting HasPositiveOrbit Points action data fiberEquivPUnit hasPositiveOrbit_iff_oldSupport_pos hasPositiveOrbit_or_allCritical hasPositiveOrbit_or_isEvenCritical localModel multiplicity_eq_one multiplicity_oldSupport_sum multiplicity_parameter_sum occurrence_oldSupport_sum occurrence_parameter_sum oldSupport oldSupportAt oldSupport_le_halfDegree orbitIndex_eq_fst parameter parameter_sum pointsFintype two_mul_parameter_eq_orbit_card
open S16JointOrbitData
open SymmetricSubgroupAsymptotics.BinaryS16SourceOrbitReindex hiding Actual Occurrence assemble_occurrencePointEquiv occurrenceEquiv occurrenceEquiv_fst occurrenceEquiv_orbit occurrenceEquiv_orbitIndex occurrenceLocalPointEquiv occurrenceLocalPointEquiv_chart occurrencePointEquiv occurrencePointEquiv_fst profilePointEquiv profilePointEquiv_chart
open S16SourceOrbitReindex
variable {N : ℕ} (C : BinaryS16DirectFixedSupportClosure.SupportIndex N)

abbrev Actual := S16DirectPhysicalTarget.Actual C

section Matched

variable {H K : Actual C}
variable (hblocks : S16DirectPhysicalEncoding.blocks C H =
  S16DirectPhysicalEncoding.blocks C K)
variable (htarget : targetSubgroup C H = targetSubgroup C K)

/-- Cast the routed word's native half-degree to the fixed ambient
half-degree. -/
abbrev parameterCast (L : Actual C) :
    Fin (2 * wordParameter (slot C L)) ≃ Fin (2 * N) :=
  wordParameterCast C L

/-- The raw ambient point equivalence forced by the two exact parameter
identities. -/
def wordAmbientPointEquiv :
    Fin (2 * wordParameter (slot C H)) ≃
      Fin (2 * wordParameter (slot C K)) :=
  (parameterCast C H).trans (parameterCast C K).symm

/-- Literal displayed points assembled on the fixed original ambient labels. -/
abbrev fixedLiteralPointChart (L : Actual C) :=
  S16DirectPhysicalTarget.fixedLiteralPointChart C L

/-- Reindexing displayed occurrences does not change their original ambient
labels. -/
theorem fixedLiteralPointChart_natural :
    (routedLiteralPointEquiv C hblocks htarget).trans
        (fixedLiteralPointChart C K) =
      fixedLiteralPointChart C H := by
  apply Equiv.ext
  rintro ⟨q,z⟩
  have hsigma :
      occurrencePointEquiv C hblocks htarget
          ⟨q,slotChart (subgroup C H) (residualSector C H) q z⟩ =
        ⟨eI C hblocks htarget q,
          slotChart (subgroup C K) (residualSector C K)
            (eI C hblocks htarget q)
            (routedDisplayedPointEquiv C hblocks htarget q z)⟩ := by
    change
      (⟨eI C hblocks htarget q,
        occurrenceLocalPointEquiv C hblocks htarget q
          (slotChart (subgroup C H) (residualSector C H) q z)⟩ :
        Σ r : Occurrence C K,
          Points (subgroup C K) (residualSector C K) r.1) = _
    exact Sigma.ext rfl (heq_of_eq (by
      simp [routedDisplayedPointEquiv]))
  calc
    fixedLiteralPointChart C K
        (routedLiteralPointEquiv C hblocks htarget ⟨q,z⟩) =
      assemble (subgroup C K) (residualSector C K)
        ⟨eI C hblocks htarget q,
          slotChart (subgroup C K) (residualSector C K)
            (eI C hblocks htarget q)
            (routedDisplayedPointEquiv C hblocks htarget q z)⟩ := rfl
    _ = assemble (subgroup C K) (residualSector C K)
        (occurrencePointEquiv C hblocks htarget
          ⟨q,slotChart (subgroup C H) (residualSector C H) q z⟩) := by
      rw [hsigma]
    _ = assemble (subgroup C H) (residualSector C H)
        ⟨q,slotChart (subgroup C H) (residualSector C H) q z⟩ :=
      assemble_occurrencePointEquiv C hblocks htarget
        ⟨q,slotChart (subgroup C H) (residualSector C H) q z⟩
    _ = fixedLiteralPointChart C H ⟨q,z⟩ := rfl

end Matched

end SymmetricSubgroupAsymptotics.OrderMoments.S16FixedLiteralNaturality

end
