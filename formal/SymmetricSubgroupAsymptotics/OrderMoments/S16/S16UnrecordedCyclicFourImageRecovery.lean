module

public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16UnrecordedCyclicFourRecovery
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16UnrecordedOrbitImageRecoveryCore
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16UnrecordedCyclicFourImageRecovery

@[expose] public section

/-!
# Complete restriction image on the unrecorded cyclic-four branch
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16UnrecordedCyclicFourImageRecovery

open SymmetricSubgroupAsymptotics.BinaryS16UnrecordedCyclicFourImageRecovery hiding cyclicFour_sourceOrbitImage_is_targetOrbitImage

open SymmetricSubgroupAsymptotics
open BinaryCarrierProfileTransport
open BinaryCarrierS16TaggedPositiveRoutes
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

/-- The complete target restriction on an unrecorded cyclic-four orbit is
the original restriction image.  The proof retains the registry chart from
the same `DegreeFourRoute`; thus no action classifier is chosen a second
time. -/
theorem cyclicFour_sourceOrbitImage_is_targetOrbitImage
    (A : S16DirectPhysicalTarget.Actual C)
    (o : OrbitProfileFromOrbits.Orbit (subgroup C A))
    (W : SmallOrbitWitness 4 (subgroup C A))
    (hpoint : Quotient.mk'' W.point = o)
    (R : DegreeFourRoute W)
    (hp : profile (subgroup C A) (residualSector C A) o =
      OrbitCertificate.cyclicFour W hpoint R) :
    ∃ p : OrbitProfileFromOrbits.Orbit (targetSubgroup C A),
      ∃ hp : p.orbit = o.orbit,
        relabelSubgroup (Set.equivOfEq hp)
            (OrbitProfileFromOrbits.orbitImage (targetSubgroup C A) p) =
          OrbitProfileFromOrbits.orbitImage (subgroup C A) o := by
  let H := subgroup C A
  let hH := residualSector C A
  generalize hprof : profile H hH o = cert at hp
  cases cert with
  | cyclicFour W' hpoint' R' =>
    have hfull : OrbitProfileFullOn mixtureAction
        (S16FusionNaturalPointChart.pointChart H hH)
        (targetSubgroup C A) := by
      simpa only [H,hH,targetSubgroup] using! targetSubgroup_full C A
    let j : Fin ((S16JointOrbitData.data H hH).multiplicity o) :=
      ⟨0,by simp⟩
    let q : Occurrence H hH := ⟨o,j⟩
    have hslot : RouteSlot H hH q =
        (S16JointAxisRouting.routeCertificate H hH q
          (OrbitCertificate.cyclicFour W' hpoint' R') hprof).axisSlot.slot :=
      routeSlot_eq_of_profile H hH q
        (OrbitCertificate.cyclicFour W' hpoint' R') hprof
    have hslotPhysical : RouteSlot H hH q = R'.certified.axisSlot.slot :=
      hslot.trans (S16JointAxisRouting.positiveRouteC4_axisSlot_slot
        H hH o j W' hpoint' R' hprof)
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
    have hc : (RouteSlot H hH q).color c = .inr none := by
      apply slot_color_eq_of_eq hslotPhysical c
      intro d
      unfold BinaryCarrierS16TaggedPositiveRoutes.DegreeFourRoute.certified at d ⊢
      unfold BinaryCarrierCertifiedRetention.CertifiedPositiveAxisSlot.ofCertificate at d ⊢
      unfold BinaryS16CanonicalCarrierProfile.SmallOrbitWitness.quotientIdentityAxisSlot at d ⊢
      unfold BinaryCarrierMenuSlots.quotientIdentitySlot at d ⊢
      unfold BinaryCarrierMenuSlots.identitySlot at d ⊢
      rfl
    let castPoint : mixturePoints ((RouteSlot H hH q).color c) ≃
        mixturePoints (.inr none) := Equiv.cast (congrArg mixturePoints hc)
    let localChart : Fin 4 ≃ o.orbit :=
      (BinaryS16JointOrbitData.certificateLocalModel H
        (.cyclicFour W' hpoint' R')).chart.pointEquiv
    let sourceChart : mixturePoints ((RouteSlot H hH q).color c) ≃ o.orbit :=
      (castPoint.trans R'.e).trans localChart
    have hsource : relabelSubgroup sourceChart
        (mixtureAction ((RouteSlot H hH q).color c)) =
        OrbitProfileFromOrbits.orbitImage H o := by
      calc
        relabelSubgroup sourceChart
            (mixtureAction ((RouteSlot H hH q).color c)) =
            relabelSubgroup localChart
              (relabelSubgroup R'.e
                (relabelSubgroup castPoint
                  (mixtureAction ((RouteSlot H hH q).color c)))) := by
          rw [relabelSubgroup_trans,relabelSubgroup_trans]
          rfl
        _ = relabelSubgroup localChart
            (relabelSubgroup R'.e (mixtureAction (.inr none))) := by
          rw [relabelSubgroup_cast_index mixturePoints mixtureAction hc]
        _ = relabelSubgroup localChart W'.action := by rw [R'.action_eq]
        _ = OrbitProfileFromOrbits.orbitImage H o :=
          (BinaryS16JointOrbitData.certificateLocalModel H
            (.cyclicFour W' hpoint' R')).chart.image_eq
    have hpointChart (y : mixturePoints ((RouteSlot H hH q).color c)) :
        ((sourceChart y : o.orbit) : Fin (2 * N)) =
          S16FusionNaturalPointChart.assemble H hH
            ⟨q,S16FusionNaturalPointChart.slotChart H hH q ⟨c,y⟩⟩ := by
      rw [assemble_apply_localModelChart]
      simp only [sourceChart,localChart,Equiv.trans_apply]
      dsimp only [q]
      symm
      change ((((S16FusionNaturalPointChart.slotChart H hH ⟨o,j⟩).trans
        (S16JointOrbitData.localModel H hH o).chart.pointEquiv)
          ⟨c,y⟩ : o.orbit) : Fin (2 * N)) = _
      exact congrArg (fun z : o.orbit => (z : Fin (2 * N)))
        (S16FusionNaturalPointChart.slotChart_trans_localChart_apply_cyclicFour
          H hH ⟨o,j⟩ W' hpoint' R' hprof c hc y)
    exact targetOrbitImage_eq_sourceOrbitImage_of_uniqueCell
      H hH hfull q c (fun _ ↦ Subsingleton.elim _ _)
        (by rw [hc]; exact cyclicFour_transitive)
        sourceChart hsource hpointChart

  | c2 e he => cases hp
  | v4 e he => cases hp
  | d8 e he => cases hp
  | e8 e he => cases hp
  | carrier8 W hpoint R => cases hp
  | carrier16 W hpoint R => cases hp

end SymmetricSubgroupAsymptotics.OrderMoments.S16UnrecordedCyclicFourImageRecovery

end
