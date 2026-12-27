module

public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16UnrecordedC2V4Recovery
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16UnrecordedOrbitImageRecoveryCore
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16UnrecordedC2V4ImageRecovery

@[expose] public section

/-!
# Complete restriction images on the unrecorded C2 and V4 branches

This is the carrier-sector copy of `BinaryS16UnrecordedC2V4ImageRecovery`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16UnrecordedC2V4ImageRecovery`.

The earlier orbit lemmas only retained equality of point sets.  These
strengthen them to equality of the complete permutation images on those
sets.  In both branches the routed slot is the one-cell identity slot, so
the fusion-natural displayed chart reduces to the critical chart stored in
the original certificate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16UnrecordedC2V4ImageRecovery

open SymmetricSubgroupAsymptotics.BinaryS16UnrecordedC2V4ImageRecovery hiding c2_sourceOrbitImage_is_targetOrbitImage v4_sourceOrbitImage_is_targetOrbitImage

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
open SymmetricSubgroupAsymptotics.BinaryS16UnrecordedOrbitImageAccessor hiding assemble_apply_localModelChart targetOrbitImage_eq_sourceBlockAction_of_uniqueCell
open S16UnrecordedOrbitImageAccessor
open SymmetricSubgroupAsymptotics.BinaryS16UnrecordedOrbitImageRecoveryCore hiding targetOrbitImage_eq_sourceOrbitImage_of_uniqueCell
open S16UnrecordedOrbitImageRecoveryCore
variable {N : ℕ}
variable (C : SupportIndex N)

/-- The full physical-target restriction on an unrecorded C2 source orbit
is the original C2 restriction image. -/
theorem c2_sourceOrbitImage_is_targetOrbitImage
    (A : S16DirectPhysicalTarget.Actual C)
    (o : OrbitProfileFromOrbits.Orbit (subgroup C A))
    (e : criticalActionPoints .c2 ≃ o.orbit)
    (he : relabelSubgroup e (criticalActionSubgroup .c2) =
      OrbitProfileFromOrbits.orbitImage (subgroup C A) o)
    (hp : profile (subgroup C A) (residualSector C A) o =
      OrbitCertificate.c2 e he) :
    ∃ p : OrbitProfileFromOrbits.Orbit (targetSubgroup C A),
      ∃ hp : p.orbit = o.orbit,
        relabelSubgroup (Set.equivOfEq hp)
            (OrbitProfileFromOrbits.orbitImage (targetSubgroup C A) p) =
          OrbitProfileFromOrbits.orbitImage (subgroup C A) o := by
  let H := subgroup C A
  let hH := residualSector C A
  generalize hprof : profile H hH o = cert at hp
  cases cert with
  | c2 e' he' =>
    have hfull : OrbitProfileFullOn mixtureAction
        (S16FusionNaturalPointChart.pointChart H hH)
        (targetSubgroup C A) := by
      simpa only [H,hH,targetSubgroup] using! targetSubgroup_full C A
    let j : Fin ((S16JointOrbitData.data H hH).multiplicity o) :=
      ⟨0,by simp⟩
    let q : Occurrence H hH := ⟨o,j⟩
    have hslot : RouteSlot H hH q =
        (S16JointAxisRouting.routeCertificate H hH q
          (OrbitCertificate.c2 e' he') hprof).axisSlot.slot :=
      routeSlot_eq_of_profile H hH q (OrbitCertificate.c2 e' he') hprof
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
    let castPoint : mixturePoints ((RouteSlot H hH q).color c) ≃
        criticalActionPoints .c2 :=
      Equiv.cast (congrArg mixturePoints hc)
    let sourceChart : mixturePoints ((RouteSlot H hH q).color c) ≃ o.orbit :=
      castPoint.trans e'
    have hsource : relabelSubgroup sourceChart
        (mixtureAction ((RouteSlot H hH q).color c)) =
        OrbitProfileFromOrbits.orbitImage H o := by
      calc
        relabelSubgroup sourceChart
            (mixtureAction ((RouteSlot H hH q).color c)) =
            relabelSubgroup e'
              (relabelSubgroup castPoint
                (mixtureAction ((RouteSlot H hH q).color c))) :=
          (relabelSubgroup_trans castPoint e' _).symm
        _ = relabelSubgroup e' (criticalActionSubgroup .c2) := by
          change relabelSubgroup e'
              (relabelSubgroup (Equiv.cast (congrArg mixturePoints hc))
                (mixtureAction ((RouteSlot H hH q).color c))) = _
          rw [relabelSubgroup_cast_index mixturePoints mixtureAction hc]
          rfl
        _ = OrbitProfileFromOrbits.orbitImage H o := he'
    have hpoint (y : mixturePoints ((RouteSlot H hH q).color c)) :
        ((sourceChart y : o.orbit) : Fin (2 * N)) =
          S16FusionNaturalPointChart.assemble H hH
            ⟨q,S16FusionNaturalPointChart.slotChart H hH q ⟨c,y⟩⟩ := by
      rw [assemble_apply_localModelChart]
      simp only [sourceChart,Equiv.trans_apply]
      dsimp only [q]
      symm
      change ((((S16FusionNaturalPointChart.slotChart H hH ⟨o,j⟩).trans
        (S16JointOrbitData.localModel H hH o).chart.pointEquiv)
          ⟨c,y⟩ : o.orbit) : Fin (2 * N)) = _
      exact congrArg (fun z : o.orbit => (z : Fin (2 * N)))
        (S16FusionNaturalPointChart.slotChart_trans_localChart_apply_c2
          H hH ⟨o,j⟩ e' he' hprof c hc y)
    exact targetOrbitImage_eq_sourceOrbitImage_of_uniqueCell
      H hH hfull q c (fun _ ↦ Subsingleton.elim _ _)
        (by rw [hc]; exact criticalAction_permutationTransitive .c2)
        sourceChart hsource hpoint

  | v4 e he => cases hp
  | d8 e he => cases hp
  | e8 e he => cases hp
  | cyclicFour W hpoint R => cases hp
  | carrier8 W hpoint R => cases hp
  | carrier16 W hpoint R => cases hp

/-- The full physical-target restriction on an unrecorded V4 source orbit
is the original V4 restriction image. -/
theorem v4_sourceOrbitImage_is_targetOrbitImage
    (A : S16DirectPhysicalTarget.Actual C)
    (o : OrbitProfileFromOrbits.Orbit (subgroup C A))
    (e : criticalActionPoints .v4 ≃ o.orbit)
    (he : relabelSubgroup e (criticalActionSubgroup .v4) =
      OrbitProfileFromOrbits.orbitImage (subgroup C A) o)
    (hp : profile (subgroup C A) (residualSector C A) o =
      OrbitCertificate.v4 e he) :
    ∃ p : OrbitProfileFromOrbits.Orbit (targetSubgroup C A),
      ∃ hp : p.orbit = o.orbit,
        relabelSubgroup (Set.equivOfEq hp)
            (OrbitProfileFromOrbits.orbitImage (targetSubgroup C A) p) =
          OrbitProfileFromOrbits.orbitImage (subgroup C A) o := by
  let H := subgroup C A
  let hH := residualSector C A
  generalize hprof : profile H hH o = cert at hp
  cases cert with
  | v4 e' he' =>
    have hfull : OrbitProfileFullOn mixtureAction
        (S16FusionNaturalPointChart.pointChart H hH)
        (targetSubgroup C A) := by
      simpa only [H,hH,targetSubgroup] using! targetSubgroup_full C A
    let j : Fin ((S16JointOrbitData.data H hH).multiplicity o) :=
      ⟨0,by simp⟩
    let q : Occurrence H hH := ⟨o,j⟩
    have hslot : RouteSlot H hH q =
        (S16JointAxisRouting.routeCertificate H hH q
          (OrbitCertificate.v4 e' he') hprof).axisSlot.slot :=
      routeSlot_eq_of_profile H hH q (OrbitCertificate.v4 e' he') hprof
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
    let castPoint : mixturePoints ((RouteSlot H hH q).color c) ≃
        criticalActionPoints .v4 :=
      Equiv.cast (congrArg mixturePoints hc)
    let sourceChart : mixturePoints ((RouteSlot H hH q).color c) ≃ o.orbit :=
      castPoint.trans e'
    have hsource : relabelSubgroup sourceChart
        (mixtureAction ((RouteSlot H hH q).color c)) =
        OrbitProfileFromOrbits.orbitImage H o := by
      calc
        relabelSubgroup sourceChart
            (mixtureAction ((RouteSlot H hH q).color c)) =
            relabelSubgroup e'
              (relabelSubgroup castPoint
                (mixtureAction ((RouteSlot H hH q).color c))) :=
          (relabelSubgroup_trans castPoint e' _).symm
        _ = relabelSubgroup e' (criticalActionSubgroup .v4) := by
          change relabelSubgroup e'
              (relabelSubgroup (Equiv.cast (congrArg mixturePoints hc))
                (mixtureAction ((RouteSlot H hH q).color c))) = _
          rw [relabelSubgroup_cast_index mixturePoints mixtureAction hc]
          rfl
        _ = OrbitProfileFromOrbits.orbitImage H o := he'
    have hpoint (y : mixturePoints ((RouteSlot H hH q).color c)) :
        ((sourceChart y : o.orbit) : Fin (2 * N)) =
          S16FusionNaturalPointChart.assemble H hH
            ⟨q,S16FusionNaturalPointChart.slotChart H hH q ⟨c,y⟩⟩ := by
      rw [assemble_apply_localModelChart]
      simp only [sourceChart,Equiv.trans_apply]
      dsimp only [q]
      symm
      change ((((S16FusionNaturalPointChart.slotChart H hH ⟨o,j⟩).trans
        (S16JointOrbitData.localModel H hH o).chart.pointEquiv)
          ⟨c,y⟩ : o.orbit) : Fin (2 * N)) = _
      exact congrArg (fun z : o.orbit => (z : Fin (2 * N)))
        (S16FusionNaturalPointChart.slotChart_trans_localChart_apply_v4
          H hH ⟨o,j⟩ e' he' hprof c hc y)
    exact targetOrbitImage_eq_sourceOrbitImage_of_uniqueCell
      H hH hfull q c (fun _ ↦ Subsingleton.elim _ _)
        (by rw [hc]; exact criticalAction_permutationTransitive .v4)
        sourceChart hsource hpoint

  | c2 e he => cases hp
  | d8 e he => cases hp
  | e8 e he => cases hp
  | cyclicFour W hpoint R => cases hp
  | carrier8 W hpoint R => cases hp
  | carrier16 W hpoint R => cases hp

end SymmetricSubgroupAsymptotics.OrderMoments.S16UnrecordedC2V4ImageRecovery

end
