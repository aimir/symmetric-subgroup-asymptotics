module

public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16UnrecordedOrbitCell
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16UnrecordedC2V4Recovery

@[expose] public section

/-!
# Recovering the unrecorded C2 and V4 source orbits

This is the carrier-sector copy of `BinaryS16UnrecordedC2V4Recovery`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16UnrecordedC2V4Recovery`.

These public branch lemmas isolate the C2 and V4 cases of the unrecorded
source-orbit recovery theorem.  Each one exposes the chosen critical
certificate as a hypothesis and identifies the source orbit with a literal
orbit of the explicit relabelled raw target subgroup.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16UnrecordedC2V4Recovery

open SymmetricSubgroupAsymptotics.BinaryS16UnrecordedC2V4Recovery hiding c2_sourceOrbit_is_targetOrbit v4_sourceOrbit_is_targetOrbit

open SymmetricSubgroupAsymptotics
open BinaryCarrierProfileTransport
open BinaryDegreeEightPhysicalDecoration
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

/-- A source orbit carrying the critical C2 certificate is a literal orbit
of the explicit relabelled raw target subgroup. -/
theorem c2_sourceOrbit_is_targetOrbit
    (A : S16DirectPhysicalTarget.Actual C)
    (o : OrbitProfileFromOrbits.Orbit (subgroup C A))
    (e : criticalActionPoints .c2 ≃ o.orbit)
    (he : relabelSubgroup e (criticalActionSubgroup .c2) =
      OrbitProfileFromOrbits.orbitImage (subgroup C A) o)
    (hp : profile (subgroup C A) (residualSector C A) o =
      OrbitCertificate.c2 e he) :
    ∃ z : Fin (2 * N),
      MulAction.orbit (targetSubgroup C A) z = o.orbit := by
  let H := subgroup C A
  let hH := residualSector C A
  change profile H hH o = OrbitCertificate.c2 e he at hp
  have hfull : OrbitProfileFullOn mixtureAction
      (S16FusionNaturalPointChart.pointChart H hH)
      (targetSubgroup C A) := by
    simpa only [H,hH,targetSubgroup] using! targetSubgroup_full C A
  let j : Fin ((S16JointOrbitData.data H hH).multiplicity o) :=
    ⟨0,by simp⟩
  let q : Occurrence H hH := ⟨o,j⟩
  have hslot : RouteSlot H hH q =
      (S16JointAxisRouting.routeCertificate H hH q
        (OrbitCertificate.c2 e he) hp).axisSlot.slot :=
    routeSlot_eq_of_profile H hH q (OrbitCertificate.c2 e he) hp
  letI : Subsingleton (RouteSlot H hH q).Cells := by
    rw [hslot]
    unfold S16JointAxisRouting.routeCertificate
    simp only
    unfold S16JointAxisRouting.criticalRouteC2
    simp
    unfold BinaryS16JointAxisRouting.criticalCertifiedSlot
    unfold BinaryCarrierMenuSlots.quotientIdentitySlot
    unfold BinaryCarrierMenuSlots.identitySlot
    unfold BinaryCarrierCertifiedRetention.CertifiedSlot.ofCertificate
    dsimp
    infer_instance
  letI : Nonempty (RouteSlot H hH q).Cells := by
    rw [hslot]
    unfold S16JointAxisRouting.routeCertificate
    simp only
    unfold S16JointAxisRouting.criticalRouteC2
    simp
    unfold BinaryS16JointAxisRouting.criticalCertifiedSlot
    unfold BinaryCarrierMenuSlots.quotientIdentitySlot
    unfold BinaryCarrierMenuSlots.identitySlot
    unfold BinaryCarrierCertifiedRetention.CertifiedSlot.ofCertificate
    dsimp
    infer_instance
  let c : (RouteSlot H hH q).Cells := Classical.choice inferInstance
  apply targetOrbit_eq_sourceOrbit_of_uniqueCell H hH hfull q c
    (fun _ ↦ Subsingleton.elim _ _)
  have hc : (RouteSlot H hH q).color c = .inl .c2 := by
    apply slot_color_eq_of_eq hslot c
    intro d
    unfold S16JointAxisRouting.routeCertificate at d ⊢
    simp only at d ⊢
    unfold S16JointAxisRouting.criticalRouteC2 at d ⊢
    simp at d ⊢
    unfold BinaryS16JointAxisRouting.criticalCertifiedSlot at d ⊢
    unfold BinaryCarrierMenuSlots.quotientIdentitySlot at d ⊢
    unfold BinaryCarrierMenuSlots.identitySlot at d ⊢
    rfl
  rw [hc]
  exact criticalAction_permutationTransitive .c2

/-- A source orbit carrying the critical V4 certificate is a literal orbit
of the explicit relabelled raw target subgroup. -/
theorem v4_sourceOrbit_is_targetOrbit
    (A : S16DirectPhysicalTarget.Actual C)
    (o : OrbitProfileFromOrbits.Orbit (subgroup C A))
    (e : criticalActionPoints .v4 ≃ o.orbit)
    (he : relabelSubgroup e (criticalActionSubgroup .v4) =
      OrbitProfileFromOrbits.orbitImage (subgroup C A) o)
    (hp : profile (subgroup C A) (residualSector C A) o =
      OrbitCertificate.v4 e he) :
    ∃ z : Fin (2 * N),
      MulAction.orbit (targetSubgroup C A) z = o.orbit := by
  let H := subgroup C A
  let hH := residualSector C A
  change profile H hH o = OrbitCertificate.v4 e he at hp
  have hfull : OrbitProfileFullOn mixtureAction
      (S16FusionNaturalPointChart.pointChart H hH)
      (targetSubgroup C A) := by
    simpa only [H,hH,targetSubgroup] using! targetSubgroup_full C A
  let j : Fin ((S16JointOrbitData.data H hH).multiplicity o) :=
    ⟨0,by simp⟩
  let q : Occurrence H hH := ⟨o,j⟩
  have hslot : RouteSlot H hH q =
      (S16JointAxisRouting.routeCertificate H hH q
        (OrbitCertificate.v4 e he) hp).axisSlot.slot :=
    routeSlot_eq_of_profile H hH q (OrbitCertificate.v4 e he) hp
  letI : Subsingleton (RouteSlot H hH q).Cells := by
    rw [hslot]
    unfold S16JointAxisRouting.routeCertificate
    simp only
    unfold S16JointAxisRouting.criticalRouteV4
    simp
    unfold BinaryS16JointAxisRouting.criticalCertifiedSlot
    unfold BinaryCarrierMenuSlots.quotientIdentitySlot
    unfold BinaryCarrierMenuSlots.identitySlot
    unfold BinaryCarrierCertifiedRetention.CertifiedSlot.ofCertificate
    dsimp
    infer_instance
  letI : Nonempty (RouteSlot H hH q).Cells := by
    rw [hslot]
    unfold S16JointAxisRouting.routeCertificate
    simp only
    unfold S16JointAxisRouting.criticalRouteV4
    simp
    unfold BinaryS16JointAxisRouting.criticalCertifiedSlot
    unfold BinaryCarrierMenuSlots.quotientIdentitySlot
    unfold BinaryCarrierMenuSlots.identitySlot
    unfold BinaryCarrierCertifiedRetention.CertifiedSlot.ofCertificate
    dsimp
    infer_instance
  let c : (RouteSlot H hH q).Cells := Classical.choice inferInstance
  apply targetOrbit_eq_sourceOrbit_of_uniqueCell H hH hfull q c
    (fun _ ↦ Subsingleton.elim _ _)
  have hc : (RouteSlot H hH q).color c = .inl .v4 := by
    apply slot_color_eq_of_eq hslot c
    intro d
    unfold S16JointAxisRouting.routeCertificate at d ⊢
    simp only at d ⊢
    unfold S16JointAxisRouting.criticalRouteV4 at d ⊢
    simp at d ⊢
    unfold BinaryS16JointAxisRouting.criticalCertifiedSlot at d ⊢
    unfold BinaryCarrierMenuSlots.quotientIdentitySlot at d ⊢
    unfold BinaryCarrierMenuSlots.identitySlot at d ⊢
    rfl
  rw [hc]
  exact criticalAction_permutationTransitive .v4

end SymmetricSubgroupAsymptotics.OrderMoments.S16UnrecordedC2V4Recovery

end
