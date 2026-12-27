module

public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16UnrecordedOrbitCell
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16UnrecordedCyclicFourRecovery

@[expose] public section

/-!
# Recovering an unrecorded cyclic-four S16 source orbit

This is the carrier-sector copy of `BinaryS16UnrecordedCyclicFourRecovery`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16UnrecordedCyclicFourRecovery`.

The cyclic-four certificate has one routed cell.  Fullness of the physical
target on the fusion-natural chart and transitivity of the regular
cyclic-four action therefore identify that cell with the complete source
orbit.

The two carrier constructors are recorded by definition; short public
contradiction lemmas expose that fact for the remaining branches of the
unrecorded-orbit recovery theorem.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16UnrecordedCyclicFourRecovery

open SymmetricSubgroupAsymptotics.BinaryS16UnrecordedCyclicFourRecovery hiding carrier16_profile_not_unrecorded carrier8_profile_not_unrecorded cyclicFour_sourceOrbit_is_targetOrbit

open SymmetricSubgroupAsymptotics
open BinaryCarrierProfileTransport
open BinaryCarrierS16TaggedPositiveRoutes
open BinaryDegreeEightPhysicalDecoration
open BinaryDegreeEightSixteenPhysicalDecoration
open SymmetricSubgroupAsymptotics.BinaryS16CanonicalCarrierProfile hiding HasPositiveSupport ResidualSector checkedProfile checked_hasPositiveSupport_or_allCritical checked_hasPositiveSupport_or_isEvenCritical exists_realization hasPositiveSupport_or_allCritical hasPositiveSupport_or_isEvenCritical profile profile_realizes
open S16CanonicalCarrierProfile
open SymmetricSubgroupAsymptotics.BinaryS16CanonicalMixedBlockTable hiding RecordedOrbit recordAt recordAt_leastPoint recordOf recordOf_leastPoint recordedOrbitFintype recordedOrbit_card_le_oldSupport recorded_oldSupport_pos supportToken supportToken_injective table
open S16CanonicalMixedBlockTable
open SymmetricSubgroupAsymptotics.BinaryS16DirectCertifiedOrbitProfile hiding orbitCertificate_nonempty profile profileColor profile_realizes
open S16DirectCertifiedOrbitProfile
open SymmetricSubgroupAsymptotics.BinaryS16DirectFixedSupportClosure hiding FixedSupportFamily directOldSupport directOldSupport_le directOldSupport_pos positiveResidualSigmaEquiv positiveResidual_card_eq_sum positiveResidual_card_le_packed_sum_of_keyFibre_subsingleton residual_card_le_critical_add_packed_sum_of_keyFibre_subsingleton supportIndex
open S16DirectFixedSupportClosure
open SymmetricSubgroupAsymptotics.BinaryS16DirectPhysicalEncoding hiding Actual ReflectsPhysicalKey ReflectsTargetSubgroup actual_ext blocks keyFibre_subsingleton_of_physicalKey_injective keyFibre_subsingleton_of_reflection keyFibre_subsingleton_of_targetSubgroup_reflection physicalEncodingOfPhysicalKeyInjective physicalEncodingOfReflection physicalEncodingOfTargetSubgroupReflection physicalKey physicalKey_injective_of_reflection physicalKey_injective_of_targetSubgroup_reflection positiveResidual_card_le_packed_sum_of_reflection positiveResidual_card_le_packed_sum_of_targetSubgroup_reflection rawBlocks reflectsPhysicalKey_of_reflectsTargetSubgroup residual_card_le_critical_add_packed_sum_of_reflection residual_card_le_critical_add_packed_sum_of_targetSubgroup_reflection targetSubgroup
open S16DirectPhysicalEncoding
open SymmetricSubgroupAsymptotics.BinaryS16DirectPhysicalTarget hiding Actual ambientEmbedding_wordPointChart blocks fixedLiteralPointChart hasNoncritical oldSupport_eq oldSupport_pos parameter_eq rawTarget residualSector retention slot subgroup target wordLiteralPointChart wordLiteralPointChart_eq wordLiteralPointChart_trans_parameterCast wordParameterCast wordPointChart wordSource
open S16DirectPhysicalTarget
open SymmetricSubgroupAsymptotics.BinaryS16TargetOrbitAccessor hiding rawTarget_full targetSubgroup_full
open S16TargetOrbitAccessor
open SymmetricSubgroupAsymptotics.BinaryS16UnrecordedOrbitCell hiding Cell Occurrence RouteSlot assemble_block cellColor cellPointChart cellPointChart_apply routeSlot_eq_of_profile slotChart_fixedCell_surjective targetOrbit_eq_sourceOrbit_of_uniqueCell target_full_on_cellPointChart
open S16UnrecordedOrbitCell
variable {N : ℕ}
variable (C : SupportIndex N)

/-- A source orbit whose retained certificate is the cyclic-four constructor
is a literal orbit of the explicit relabelled raw target subgroup. -/
theorem cyclicFour_sourceOrbit_is_targetOrbit
    (A : S16DirectPhysicalTarget.Actual C)
    (o : OrbitProfileFromOrbits.Orbit (subgroup C A))
    (W : SmallOrbitWitness 4 (subgroup C A))
    (hpoint : Quotient.mk'' W.point = o)
    (R : DegreeFourRoute W)
    (hp : profile (subgroup C A) (residualSector C A) o =
      OrbitCertificate.cyclicFour W hpoint R) :
    ∃ z : Fin (2 * N),
      MulAction.orbit (targetSubgroup C A) z = o.orbit := by
  let H := subgroup C A
  let hH := residualSector C A
  have hfull : OrbitProfileFullOn mixtureAction
      (S16FusionNaturalPointChart.pointChart H hH)
      (targetSubgroup C A) := by
    simpa only [H,hH,targetSubgroup] using! targetSubgroup_full C A
  let j : Fin ((S16JointOrbitData.data H hH).multiplicity o) :=
    ⟨0,by simp⟩
  let q : Occurrence H hH := ⟨o,j⟩
  have hslot : RouteSlot H hH q =
      (S16JointAxisRouting.routeCertificate H hH q
        (OrbitCertificate.cyclicFour W hpoint R) hp).axisSlot.slot :=
    routeSlot_eq_of_profile H hH q
      (OrbitCertificate.cyclicFour W hpoint R) hp
  have hslotPhysical : RouteSlot H hH q = R.certified.axisSlot.slot :=
    hslot.trans (S16JointAxisRouting.positiveRouteC4_axisSlot_slot
      H hH o j W hpoint R hp)
  letI : Subsingleton (RouteSlot H hH q).Cells := by
    rw [hslotPhysical]
    unfold BinaryCarrierS16TaggedPositiveRoutes.DegreeFourRoute.certified
    unfold BinaryCarrierCertifiedRetention.CertifiedPositiveAxisSlot.ofCertificate
    unfold BinaryS16CanonicalCarrierProfile.SmallOrbitWitness.quotientIdentityAxisSlot
    unfold BinaryCarrierMenuSlots.quotientIdentitySlot
    unfold BinaryCarrierMenuSlots.identitySlot
    unfold BinaryCarrierCertifiedRetention.CertifiedSlot.ofCertificate
    dsimp
    infer_instance
  letI : Nonempty (RouteSlot H hH q).Cells := by
    rw [hslotPhysical]
    unfold BinaryCarrierS16TaggedPositiveRoutes.DegreeFourRoute.certified
    unfold BinaryCarrierCertifiedRetention.CertifiedPositiveAxisSlot.ofCertificate
    unfold BinaryS16CanonicalCarrierProfile.SmallOrbitWitness.quotientIdentityAxisSlot
    unfold BinaryCarrierMenuSlots.quotientIdentitySlot
    unfold BinaryCarrierMenuSlots.identitySlot
    unfold BinaryCarrierCertifiedRetention.CertifiedSlot.ofCertificate
    dsimp
    infer_instance
  let c : (RouteSlot H hH q).Cells := Classical.choice inferInstance
  apply targetOrbit_eq_sourceOrbit_of_uniqueCell H hH hfull q c
    (fun _ ↦ Subsingleton.elim _ _)
  have hc : (RouteSlot H hH q).color c = .inr none := by
    apply slot_color_eq_of_eq hslotPhysical c
    intro d
    unfold BinaryCarrierS16TaggedPositiveRoutes.DegreeFourRoute.certified at d ⊢
    unfold BinaryCarrierCertifiedRetention.CertifiedPositiveAxisSlot.ofCertificate at d ⊢
    unfold BinaryS16CanonicalCarrierProfile.SmallOrbitWitness.quotientIdentityAxisSlot at d ⊢
    unfold BinaryCarrierMenuSlots.quotientIdentitySlot at d ⊢
    unfold BinaryCarrierMenuSlots.identitySlot at d ⊢
    rfl
  rw [hc]
  exact cyclicFour_transitive

/-- A degree-eight carrier profile cannot have an absent mixed-table record. -/
theorem carrier8_profile_not_unrecorded
    (A : S16DirectPhysicalTarget.Actual C)
    (o : OrbitProfileFromOrbits.Orbit (subgroup C A))
    (W : BinaryDegreeEightNormalizerSaturatedDirect.OrbitWitness
      (subgroup C A))
    (hpoint : Quotient.mk'' W.point = o)
    (R : DegreeEightRoute W.action W.axis)
    (hp : profile (subgroup C A) (residualSector C A) o =
      OrbitCertificate.carrier8 W hpoint R)
    (hunrecorded : recordAt (subgroup C A) (residualSector C A) o = none) :
    False := by
  simpa [recordAt,recordOfCertificate,hp] using! hunrecorded

/-- A degree-sixteen carrier profile cannot have an absent mixed-table
record. -/
theorem carrier16_profile_not_unrecorded
    (A : S16DirectPhysicalTarget.Actual C)
    (o : OrbitProfileFromOrbits.Orbit (subgroup C A))
    (W : BinaryDegree16PhysicalAnalyticClosure.OrbitWitness (subgroup C A))
    (hpoint : Quotient.mk'' W.point = o)
    (R : DegreeSixteenRoute W.action W.axis)
    (hp : profile (subgroup C A) (residualSector C A) o =
      OrbitCertificate.carrier16 W hpoint R)
    (hunrecorded : recordAt (subgroup C A) (residualSector C A) o = none) :
    False := by
  simpa [recordAt,recordOfCertificate,hp] using! hunrecorded

end SymmetricSubgroupAsymptotics.OrderMoments.S16UnrecordedCyclicFourRecovery

end
