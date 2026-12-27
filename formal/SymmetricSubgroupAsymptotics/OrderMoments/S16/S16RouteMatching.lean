module

public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16RouteSlotSkeleton
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16SourceOrbitRecordStatus
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16SourceOrbitReindex
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16RouteMatching

@[expose] public section

/-!
# Matching the S16 route skeleton across a physical key fibre

This is the carrier-sector copy of `BinaryS16RouteMatching`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16RouteMatching`.

The source-orbit reindexing preserves the literal mixed record.  Consequently
it preserves the four-valued proper-carrier discriminator before any
dependent quotient type is compared.  Proper occurrences therefore use the
same fixed exceptional slot; every other occurrence exposes a literal
quotient-identity presentation on both sides.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16RouteMatching

open SymmetricSubgroupAsymptotics.BinaryS16RouteMatching hiding Actual matched_identityPresentations matched_proper_slots properKindAt_occurrenceEquiv

open SymmetricSubgroupAsymptotics
open BinaryCarrierMenuSlots
open SymmetricSubgroupAsymptotics.BinaryS16DirectPhysicalEncoding hiding Actual ReflectsPhysicalKey ReflectsTargetSubgroup actual_ext blocks keyFibre_subsingleton_of_physicalKey_injective keyFibre_subsingleton_of_reflection keyFibre_subsingleton_of_targetSubgroup_reflection physicalEncodingOfPhysicalKeyInjective physicalEncodingOfReflection physicalEncodingOfTargetSubgroupReflection physicalKey physicalKey_injective_of_reflection physicalKey_injective_of_targetSubgroup_reflection positiveResidual_card_le_packed_sum_of_reflection positiveResidual_card_le_packed_sum_of_targetSubgroup_reflection rawBlocks reflectsPhysicalKey_of_reflectsTargetSubgroup residual_card_le_critical_add_packed_sum_of_reflection residual_card_le_critical_add_packed_sum_of_targetSubgroup_reflection targetSubgroup
open S16DirectPhysicalEncoding
open SymmetricSubgroupAsymptotics.BinaryS16DirectPhysicalTarget hiding Actual ambientEmbedding_wordPointChart blocks fixedLiteralPointChart hasNoncritical oldSupport_eq oldSupport_pos parameter_eq rawTarget residualSector retention slot subgroup target wordLiteralPointChart wordLiteralPointChart_eq wordLiteralPointChart_trans_parameterCast wordParameterCast wordPointChart wordSource
open S16DirectPhysicalTarget
open SymmetricSubgroupAsymptotics.BinaryS16JointOrbitData hiding AxisRouting HasPositiveOrbit Points action data fiberEquivPUnit hasPositiveOrbit_iff_oldSupport_pos hasPositiveOrbit_or_allCritical hasPositiveOrbit_or_isEvenCritical localModel multiplicity_eq_one multiplicity_oldSupport_sum multiplicity_parameter_sum occurrence_oldSupport_sum occurrence_parameter_sum oldSupport oldSupportAt oldSupport_le_halfDegree orbitIndex_eq_fst parameter parameter_sum pointsFintype two_mul_parameter_eq_orbit_card
open S16JointOrbitData
open SymmetricSubgroupAsymptotics.BinaryS16RouteSlotSkeleton hiding axisRouting_identityPresentation_of_properKindAt_eq_none axisRouting_proper_or_identity axisRouting_proper_or_noProper criticalRouteC2_identityPresentation criticalRouteD8_identityPresentation criticalRouteE8_identityPresentation criticalRouteV4_identityPresentation positiveRouteC16_slot_eq_exceptional positiveRouteC8_slot_eq_exceptional properKindAt properKindAt_eq_certificateProperKind routeCertificate_identityPresentation routeCertificate_slot_eq_exceptional
open S16RouteSlotSkeleton
open SymmetricSubgroupAsymptotics.BinaryS16SourceOrbitRecordStatus hiding Actual sourceOrbitEquiv_recordAt sourceOrbitEquiv_recorded sourceOrbitEquiv_unrecorded
open S16SourceOrbitRecordStatus
open SymmetricSubgroupAsymptotics.BinaryS16SourceOrbitReindex hiding Actual Occurrence assemble_occurrencePointEquiv occurrenceEquiv occurrenceEquiv_fst occurrenceEquiv_orbit occurrenceEquiv_orbitIndex occurrenceLocalPointEquiv occurrenceLocalPointEquiv_chart occurrencePointEquiv occurrencePointEquiv_fst profilePointEquiv profilePointEquiv_chart
open S16SourceOrbitReindex
variable {N : ℕ} (C : BinaryS16DirectFixedSupportClosure.SupportIndex N)

abbrev Actual := S16DirectPhysicalTarget.Actual C

/-- The proper-carrier discriminator is invariant under the exact occurrence
reindexing furnished by equality of the two physical keys. -/
theorem properKindAt_occurrenceEquiv
    {H K : Actual C}
    (hblocks : S16DirectPhysicalEncoding.blocks C H =
      S16DirectPhysicalEncoding.blocks C K)
    (htarget : targetSubgroup C H = targetSubgroup C K)
    (q : Occurrence C H) :
    properKindAt (subgroup C K) (residualSector C K)
        (occurrenceEquiv C hblocks htarget q).1 =
      properKindAt (subgroup C H) (residualSector C H) q.1 := by
  unfold properKindAt
  rw [occurrenceEquiv_fst C hblocks htarget q]
  rw [sourceOrbitEquiv_recordAt C hblocks htarget q.1]

/-- If one side uses a proper carrier, both routed occurrences are literally
the same one of the four exceptional slots. -/
theorem matched_proper_slots
    {H K : Actual C}
    (hblocks : S16DirectPhysicalEncoding.blocks C H =
      S16DirectPhysicalEncoding.blocks C K)
    (htarget : targetSubgroup C H = targetSubgroup C K)
    (q : Occurrence C H) (e : Exceptional)
    (hkind : properKindAt (subgroup C H) (residualSector C H) q.1 = some e) :
    (S16JointAxisRouting.axisRouting
        (subgroup C H) (residualSector C H) q).axisSlot.slot =
        exceptionalSlot e ∧
      (S16JointAxisRouting.axisRouting
        (subgroup C K) (residualSector C K)
        (occurrenceEquiv C hblocks htarget q)).axisSlot.slot =
        exceptionalSlot e := by
  have hkindK : properKindAt (subgroup C K) (residualSector C K)
      (occurrenceEquiv C hblocks htarget q).1 = some e := by
    rw [properKindAt_occurrenceEquiv C hblocks htarget q]
    exact hkind
  have extract
      (L : Actual C) (r : Occurrence C L)
      (hr : properKindAt (subgroup C L) (residualSector C L) r.1 = some e) :
      (S16JointAxisRouting.axisRouting
        (subgroup C L) (residualSector C L) r).axisSlot.slot =
          exceptionalSlot e := by
    rcases axisRouting_proper_or_noProper
      (subgroup C L) (residualSector C L) r with hproper | hnone
    · obtain ⟨e',he',hslot⟩ := hproper
      have : e' = e := Option.some.inj (he'.symm.trans hr)
      simpa only [this] using! hslot
    · rw [hr] at hnone
      contradiction
  exact ⟨extract H q hkind,
    extract K (occurrenceEquiv C hblocks htarget q) hkindK⟩

/-- In the complementary branch both matched routes retain their actual
normal subgroup as a quotient-identity presentation. -/
def matched_identityPresentations
    {H K : Actual C}
    (hblocks : S16DirectPhysicalEncoding.blocks C H =
      S16DirectPhysicalEncoding.blocks C K)
    (htarget : targetSubgroup C H = targetSubgroup C K)
    (q : Occurrence C H)
    (hkind : properKindAt (subgroup C H) (residualSector C H) q.1 = none) :
    IdentityPresentation
        (S16JointAxisRouting.axisRouting
          (subgroup C H) (residualSector C H) q).axisSlot.slot ×
      IdentityPresentation
        (S16JointAxisRouting.axisRouting
          (subgroup C K) (residualSector C K)
          (occurrenceEquiv C hblocks htarget q)).axisSlot.slot := by
  have hkindK : properKindAt (subgroup C K) (residualSector C K)
      (occurrenceEquiv C hblocks htarget q).1 = none := by
    rw [properKindAt_occurrenceEquiv C hblocks htarget q]
    exact hkind
  exact
    ⟨axisRouting_identityPresentation_of_properKindAt_eq_none
        (subgroup C H) (residualSector C H) q hkind,
      axisRouting_identityPresentation_of_properKindAt_eq_none
        (subgroup C K) (residualSector C K)
        (occurrenceEquiv C hblocks htarget q) hkindK⟩

end SymmetricSubgroupAsymptotics.OrderMoments.S16RouteMatching

end
