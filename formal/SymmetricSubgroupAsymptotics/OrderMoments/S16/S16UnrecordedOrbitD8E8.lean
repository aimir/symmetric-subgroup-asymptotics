module

public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16UnrecordedOrbitCell
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16UnrecordedOrbitD8E8

@[expose] public section

/-!
# The D8 and E8 unrecorded S16 source-orbit branches

This is the carrier-sector copy of `BinaryS16UnrecordedOrbitD8E8`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16UnrecordedOrbitD8E8`.

These public helpers isolate the two exceptional critical-action branches of
`S16UnrecordedOrbitRecovery.unrecorded_sourceOrbit_is_targetOrbit`.
Each branch is a one-cell route, so exact fullness of the physical target
identifies that target orbit with the original source orbit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16UnrecordedOrbitD8E8

open SymmetricSubgroupAsymptotics.BinaryS16UnrecordedOrbitD8E8 hiding d8_sourceOrbit_is_targetOrbit e8_sourceOrbit_is_targetOrbit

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

/-- A source orbit carrying the critical D8 profile is a literal orbit of the
explicit relabelled raw target subgroup. -/
theorem d8_sourceOrbit_is_targetOrbit
    (C : SupportIndex N)
    (A : S16DirectPhysicalTarget.Actual C)
    (o : OrbitProfileFromOrbits.Orbit (subgroup C A))
    {e : criticalActionPoints .d8 ≃ o.orbit}
    {he : relabelSubgroup e (criticalActionSubgroup .d8) =
      OrbitProfileFromOrbits.orbitImage (subgroup C A) o}
    (hp : profile (subgroup C A) (residualSector C A) o = OrbitCertificate.d8 e he) :
    ∃ z : Fin (2 * N),
      MulAction.orbit (targetSubgroup C A) z = o.orbit := by
  let H := subgroup C A
  let hH := residualSector C A
  have hfull : OrbitProfileFullOn mixtureAction
      (S16FusionNaturalPointChart.pointChart H hH)
      (targetSubgroup C A) := by
    simpa only [H,hH,targetSubgroup] using! targetSubgroup_full C A
  let j : Fin ((S16JointOrbitData.data H hH).multiplicity o) :=
    ⟨0,by simp [H,hH,hp]⟩
  let q : Occurrence H hH := ⟨o,j⟩
  have hslot : RouteSlot H hH q =
      (S16JointAxisRouting.routeCertificate H hH q
        (OrbitCertificate.d8 e he) hp).axisSlot.slot :=
    routeSlot_eq_of_profile H hH q (OrbitCertificate.d8 e he) hp
  letI : Subsingleton (RouteSlot H hH q).Cells := by
    rw [hslot]
    unfold S16JointAxisRouting.routeCertificate
    simp only
    unfold S16JointAxisRouting.criticalRouteD8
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
    unfold S16JointAxisRouting.criticalRouteD8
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
  have hc : (RouteSlot H hH q).color c = .inl .d8 := by
    apply slot_color_eq_of_eq hslot c
    intro d
    unfold S16JointAxisRouting.routeCertificate at d ⊢
    simp only at d ⊢
    unfold S16JointAxisRouting.criticalRouteD8 at d ⊢
    simp at d ⊢
    unfold BinaryS16JointAxisRouting.criticalCertifiedSlot at d ⊢
    unfold BinaryCarrierMenuSlots.quotientIdentitySlot at d ⊢
    unfold BinaryCarrierMenuSlots.identitySlot at d ⊢
    rfl
  rw [hc]
  exact criticalAction_permutationTransitive .d8

/-- A source orbit carrying the critical E8 profile is a literal orbit of the
explicit relabelled raw target subgroup. -/
theorem e8_sourceOrbit_is_targetOrbit
    (C : SupportIndex N)
    (A : S16DirectPhysicalTarget.Actual C)
    (o : OrbitProfileFromOrbits.Orbit (subgroup C A))
    {e : criticalActionPoints .e8 ≃ o.orbit}
    {he : relabelSubgroup e (criticalActionSubgroup .e8) =
      OrbitProfileFromOrbits.orbitImage (subgroup C A) o}
    (hp : profile (subgroup C A) (residualSector C A) o = OrbitCertificate.e8 e he) :
    ∃ z : Fin (2 * N),
      MulAction.orbit (targetSubgroup C A) z = o.orbit := by
  let H := subgroup C A
  let hH := residualSector C A
  have hfull : OrbitProfileFullOn mixtureAction
      (S16FusionNaturalPointChart.pointChart H hH)
      (targetSubgroup C A) := by
    simpa only [H,hH,targetSubgroup] using! targetSubgroup_full C A
  let j : Fin ((S16JointOrbitData.data H hH).multiplicity o) :=
    ⟨0,by simp [H,hH,hp]⟩
  let q : Occurrence H hH := ⟨o,j⟩
  have hslot : RouteSlot H hH q =
      (S16JointAxisRouting.routeCertificate H hH q
        (OrbitCertificate.e8 e he) hp).axisSlot.slot :=
    routeSlot_eq_of_profile H hH q (OrbitCertificate.e8 e he) hp
  letI : Subsingleton (RouteSlot H hH q).Cells := by
    rw [hslot]
    unfold S16JointAxisRouting.routeCertificate
    simp only
    unfold S16JointAxisRouting.criticalRouteE8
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
    unfold S16JointAxisRouting.criticalRouteE8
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
  have hc : (RouteSlot H hH q).color c = .inl .e8 := by
    apply slot_color_eq_of_eq hslot c
    intro d
    unfold S16JointAxisRouting.routeCertificate at d ⊢
    simp only at d ⊢
    unfold S16JointAxisRouting.criticalRouteE8 at d ⊢
    simp at d ⊢
    unfold BinaryS16JointAxisRouting.criticalCertifiedSlot at d ⊢
    unfold BinaryCarrierMenuSlots.quotientIdentitySlot at d ⊢
    unfold BinaryCarrierMenuSlots.identitySlot at d ⊢
    rfl
  rw [hc]
  exact criticalAction_permutationTransitive .e8

end SymmetricSubgroupAsymptotics.OrderMoments.S16UnrecordedOrbitD8E8

end
