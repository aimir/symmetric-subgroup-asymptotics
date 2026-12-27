module

public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16FinalFibreAssembly
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16FinalFibreClosure

@[expose] public section

/-!
# Unconditional closure of the direct S16 target fibre

This is the carrier-sector copy of `BinaryS16FinalFibreClosure`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16FinalFibreClosure`.

The native ambient square transports equality of the two physical targets
back through every routed carrier quotient.  The indexed reflection theorem
then recovers the complete correlated word source.  Binary-source reindexing
identifies that result with the canonical flat source, whose faithful original
orbit action recovers the labelled subgroup.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16FinalFibreClosure

open SymmetricSubgroupAsymptotics.BinaryS16FinalFibreClosure hiding Actual rawTargetSubgroup_map reflectsTargetSubgroup subgroup_eq wordSource_map

open SymmetricSubgroupAsymptotics
open BinaryCarrierActualDecoratedProducer
open BinaryCarrierCanonicalOrbitPhysicalEncoding
open BinaryCarrierIndexedAlignedWordReflection
open BinaryCarrierIndexedKernelReflection
open BinaryCarrierOriginalLabelEmbedding
open BinaryCarrierOriginalLabelWordTarget
open BinaryCarrierWordClosure
open SymmetricSubgroupAsymptotics.BinaryS16CommonSourceTransport hiding Actual FlatGroup LocalAction ProfilePoints canonicalFlatGroupEquiv canonicalFlatSource_transport_iff_subgroup_eq flatAction flatAction_apply flatAction_commutes flatAction_injective flatAction_intertwine flatGroupEquiv flatGroupEquiv_apply flatSource_eq_model_comap flatSource_transport_iff_subgroup_eq localActionEquiv localActionEquiv_apply_point model_le_flatAction_range model_map_profilePointEquiv_iff profilePointEquiv_apply profilePointEquiv_trans_chart
open S16CommonSourceTransport
open SymmetricSubgroupAsymptotics.BinaryS16DirectPhysicalEncoding hiding Actual ReflectsPhysicalKey ReflectsTargetSubgroup actual_ext blocks keyFibre_subsingleton_of_physicalKey_injective keyFibre_subsingleton_of_reflection keyFibre_subsingleton_of_targetSubgroup_reflection physicalEncodingOfPhysicalKeyInjective physicalEncodingOfReflection physicalEncodingOfTargetSubgroupReflection physicalKey physicalKey_injective_of_reflection physicalKey_injective_of_targetSubgroup_reflection positiveResidual_card_le_packed_sum_of_reflection positiveResidual_card_le_packed_sum_of_targetSubgroup_reflection rawBlocks reflectsPhysicalKey_of_reflectsTargetSubgroup residual_card_le_critical_add_packed_sum_of_reflection residual_card_le_critical_add_packed_sum_of_targetSubgroup_reflection targetSubgroup
open S16DirectPhysicalEncoding
open SymmetricSubgroupAsymptotics.BinaryS16DirectPhysicalTarget hiding Actual ambientEmbedding_wordPointChart blocks fixedLiteralPointChart hasNoncritical oldSupport_eq oldSupport_pos parameter_eq rawTarget residualSector retention slot subgroup target wordLiteralPointChart wordLiteralPointChart_eq wordLiteralPointChart_trans_parameterCast wordParameterCast wordPointChart wordSource
open S16DirectPhysicalTarget
open SymmetricSubgroupAsymptotics.BinaryS16FinalFibreAssembly hiding Actual ambientEmbedding_natural
open S16FinalFibreAssembly
open SymmetricSubgroupAsymptotics.BinaryS16FinalFibrePointAssembly hiding Actual wordAmbientPointEquiv_eq wordLiteralPointChart_natural
open S16FinalFibrePointAssembly
open SymmetricSubgroupAsymptotics.BinaryS16FinalFibreReflection hiding Actual actionEquiv canonicalFlatSource_eq_of_wordSource_eq eI leftSlot literalAction_natural properSlotEq rightSlot routedCarrierEquiv routedDisplayedPointEquiv routedLiteralPointEquiv routedNaturalizer routedSourceEquiv routedSourceEquiv_eq_of_proper
open S16FinalFibreReflection
open SymmetricSubgroupAsymptotics.BinaryS16FixedLiteralNaturality hiding Actual fixedLiteralPointChart fixedLiteralPointChart_natural parameterCast wordAmbientPointEquiv
open S16FixedLiteralNaturality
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

/-- Equality on the fixed original labels is exactly raw-target transport by
the induced native ambient point equivalence. -/
theorem rawTargetSubgroup_map
    (htarget : targetSubgroup C H = targetSubgroup C K) :
    (rawTarget C H).2.1.map
        (wordAmbientPointEquiv (H := H) (K := K) C).permCongrHom.toMonoidHom =
      (rawTarget C K).2.1 := by
  change relabelSubgroup
      (wordAmbientPointEquiv (H := H) (K := K) C) (rawTarget C H).2.1 =
    (rawTarget C K).2.1
  calc
    relabelSubgroup (wordAmbientPointEquiv (H := H) (K := K) C)
        (rawTarget C H).2.1 =
      relabelSubgroup (parameterCast C K).symm
        (relabelSubgroup (parameterCast C H) (rawTarget C H).2.1) := by
      rw [relabelSubgroup_trans, wordAmbientPointEquiv_eq]
    _ = relabelSubgroup (parameterCast C K).symm
        (relabelSubgroup (parameterCast C K) (rawTarget C K).2.1) :=
      congrArg (relabelSubgroup (parameterCast C K).symm) htarget
    _ = (rawTarget C K).2.1 :=
      relabelSubgroup_symm (parameterCast C K) _

/-- The complete routed source word is reflected by the native physical
target subgroup. -/
theorem wordSource_map :
    (wordSource C H).1.map
        (indexedProductEquiv
          (U₁ := fun q => (leftSlot C q).Source)
          (U₂ := fun q => (slot C K q).Source)
          (eI C hblocks htarget)
          (routedSourceEquiv C hblocks htarget)).toMonoidHom =
      (wordSource C K).1 := by
  exact source_eq_of_physical_subgroup_eq
    (slot C H) (slot C K)
    (eI C hblocks htarget)
    (wordPointChart C H) (wordPointChart C K)
    (routedSourceEquiv C hblocks htarget)
    (routedCarrierEquiv C hblocks htarget)
    (routedNaturalizer C hblocks htarget)
    (wordAmbientPointEquiv (H := H) (K := K) C).permCongrHom
    (ambientEmbedding_natural C hblocks htarget)
    (wordSource C H) (wordSource C K)
    (rawTargetSubgroup_map C htarget)

/-- The physical target subgroup reflects the original labelled subgroup on
one fixed-support fibre. -/
theorem subgroup_eq
    (hblocks : S16DirectPhysicalEncoding.blocks C H =
      S16DirectPhysicalEncoding.blocks C K)
    (htarget : targetSubgroup C H = targetSubgroup C K) :
    subgroup C H = subgroup C K := by
  apply (canonicalFlatSource_transport_iff_subgroup_eq
    C hblocks htarget).mp
  exact canonicalFlatSource_eq_of_wordSource_eq C hblocks htarget
    (wordSource_map C hblocks htarget)

end Matched

/-- Full unconditional target-subgroup reflection on every direct S16
fixed-support fibre. -/
theorem reflectsTargetSubgroup : ReflectsTargetSubgroup C := by
  intro H K hblocks htarget
  exact subgroup_eq C hblocks htarget

end SymmetricSubgroupAsymptotics.OrderMoments.S16FinalFibreClosure

end
