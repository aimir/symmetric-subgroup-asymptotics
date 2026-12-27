module

public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierSlotCastNaturality
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16FusionNaturalPointChart
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16RouteSlotSkeleton
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16RouteActionNaturality

@[expose] public section

/-!
# Action naturality of the S16 routed point charts

This is the carrier-sector copy of `BinaryS16RouteActionNaturality`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16RouteActionNaturality`.

The source equivalence stored in a routed axis slot and the displayed-point
chart stored by the same Type-valued certificate describe the same action.
This is the semantic link needed by cross-key carrier reflection.  The first
part treats every quotient-identity route uniformly after its literal
identity presentation has been exposed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical Pointwise

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16RouteActionNaturality

open SymmetricSubgroupAsymptotics.BinaryS16RouteActionNaturality hiding axisRouting_identity_action criticalRouteC2_sourceEquiv criticalRouteD8_sourceEquiv criticalRouteE8_sourceEquiv criticalRouteV4_sourceEquiv positiveRouteC16_sourceEquiv positiveRouteC16_sourceEquiv_direct positiveRouteC4_sourceEquiv positiveRouteC4_sourceEquiv_direct positiveRouteC8_sourceEquiv positiveRouteC8_sourceEquiv_direct routeCertificate_identity_action
export SymmetricSubgroupAsymptotics.BinaryS16RouteActionNaturality (DisplayedPoints actionConjugacyEquiv_apply_point baseActionEquiv_symm_apply_point canonicalTransportData_action degreeEightRoute_identity_action degreeFourRoute_action degreeSixteenRoute_identity_action exactOrbitChart_transport_trans identityDisplayedAction identityDisplayedPointEquiv identitySlotAction localActionEquiv_symm_apply_point oneCellAction oneCellAction_apply oneCellAction_natural relabelActionEquiv relabelActionEquiv_symm_apply_point transportedCanonicalTransportData_action)

open SymmetricSubgroupAsymptotics
open BinaryCarrierMenuSlots
open BinaryCarrierProfileTransport
open BinaryCarrierSlotCastNaturality
open BinaryCarrierWordClosure
open SymmetricSubgroupAsymptotics.BinaryS16DirectCertifiedOrbitProfile hiding orbitCertificate_nonempty profile profileColor profile_realizes
open S16DirectCertifiedOrbitProfile
open SymmetricSubgroupAsymptotics.BinaryS16FusionNaturalPointChart hiding Occurrence assemble certificateSlotChart certificateSlotChartExact certificateSlotChartExact_c2 certificateSlotChartExact_carrier16 certificateSlotChartExact_carrier8 certificateSlotChartExact_cyclicFour certificateSlotChartExact_d8 certificateSlotChartExact_e8 certificateSlotChartExact_selected certificateSlotChartExact_v4 pointChart routeSlot routeSlot_eq_of_profile slotChart slotChart_trans_localChart_apply_c2 slotChart_trans_localChart_apply_cyclicFour slotChart_trans_localChart_apply_d8 slotChart_trans_localChart_apply_e8 slotChart_trans_localChart_apply_v4 slotChart_trans_localChart_eq_carrier16 slotChart_trans_localChart_eq_carrier8 slotChart_trans_localChart_eq_of_profile
open S16FusionNaturalPointChart
open SymmetricSubgroupAsymptotics.BinaryS16JointOrbitData hiding AxisRouting HasPositiveOrbit Points action data fiberEquivPUnit hasPositiveOrbit_iff_oldSupport_pos hasPositiveOrbit_or_allCritical hasPositiveOrbit_or_isEvenCritical localModel multiplicity_eq_one multiplicity_oldSupport_sum multiplicity_parameter_sum occurrence_oldSupport_sum occurrence_parameter_sum oldSupport oldSupportAt oldSupport_le_halfDegree orbitIndex_eq_fst parameter parameter_sum pointsFintype two_mul_parameter_eq_orbit_card
open S16JointOrbitData
open SymmetricSubgroupAsymptotics.BinaryS16RouteSlotSkeleton hiding axisRouting_identityPresentation_of_properKindAt_eq_none axisRouting_proper_or_identity axisRouting_proper_or_noProper criticalRouteC2_identityPresentation criticalRouteD8_identityPresentation criticalRouteE8_identityPresentation criticalRouteV4_identityPresentation positiveRouteC16_slot_eq_exceptional positiveRouteC8_slot_eq_exceptional properKindAt properKindAt_eq_certificateProperKind routeCertificate_identityPresentation routeCertificate_slot_eq_exceptional
open S16RouteSlotSkeleton
variable {N : ℕ}
variable (H : Subgroup (Equiv.Perm (Fin (2 * N))))
variable (hH : S16CanonicalCarrierProfile.ResidualSector H)

theorem criticalRouteC2_sourceEquiv
    (q : Σ o, Fin ((data H hH).multiplicity o))
    (e : criticalActionPoints .c2 ≃ q.1.orbit)
    (himage : relabelSubgroup e (criticalActionSubgroup .c2) =
      OrbitProfileFromOrbits.orbitImage H q.1)
    (hp : profile H hH q.1 = .c2 e himage) :
    (S16JointAxisRouting.criticalRouteC2
      H hH q.1 q.2 e himage hp).axisSlot.sourceEquiv =
      BinaryS16JointAxisRouting.localModelActionEquivOfEq
        (congrArg (BinaryS16JointOrbitData.certificateLocalModel H) hp) := by
  rfl

theorem criticalRouteV4_sourceEquiv
    (q : Σ o, Fin ((data H hH).multiplicity o))
    (e : criticalActionPoints .v4 ≃ q.1.orbit)
    (himage : relabelSubgroup e (criticalActionSubgroup .v4) =
      OrbitProfileFromOrbits.orbitImage H q.1)
    (hp : profile H hH q.1 = .v4 e himage) :
    (S16JointAxisRouting.criticalRouteV4
      H hH q.1 q.2 e himage hp).axisSlot.sourceEquiv =
      BinaryS16JointAxisRouting.localModelActionEquivOfEq
        (congrArg (BinaryS16JointOrbitData.certificateLocalModel H) hp) := by
  rfl

theorem criticalRouteD8_sourceEquiv
    (q : Σ o, Fin ((data H hH).multiplicity o))
    (e : criticalActionPoints .d8 ≃ q.1.orbit)
    (himage : relabelSubgroup e (criticalActionSubgroup .d8) =
      OrbitProfileFromOrbits.orbitImage H q.1)
    (hp : profile H hH q.1 = .d8 e himage) :
    (S16JointAxisRouting.criticalRouteD8
      H hH q.1 q.2 e himage hp).axisSlot.sourceEquiv =
      BinaryS16JointAxisRouting.localModelActionEquivOfEq
        (congrArg (BinaryS16JointOrbitData.certificateLocalModel H) hp) := by
  rfl

theorem criticalRouteE8_sourceEquiv
    (q : Σ o, Fin ((data H hH).multiplicity o))
    (e : criticalActionPoints .e8 ≃ q.1.orbit)
    (himage : relabelSubgroup e (criticalActionSubgroup .e8) =
      OrbitProfileFromOrbits.orbitImage H q.1)
    (hp : profile H hH q.1 = .e8 e himage) :
    (S16JointAxisRouting.criticalRouteE8
      H hH q.1 q.2 e himage hp).axisSlot.sourceEquiv =
      BinaryS16JointAxisRouting.localModelActionEquivOfEq
        (congrArg (BinaryS16JointOrbitData.certificateLocalModel H) hp) := by
  rfl

theorem positiveRouteC4_sourceEquiv
    (q : Σ o, Fin ((data H hH).multiplicity o))
    (W : BinaryS16CanonicalCarrierProfile.SmallOrbitWitness 4 H)
    (hpoint : Quotient.mk'' W.point = q.1)
    (R : BinaryCarrierS16TaggedPositiveRoutes.DegreeFourRoute W)
    (hp : profile H hH q.1 = .cyclicFour W hpoint R) :
    let hmodel : S16JointOrbitData.localModel H hH q.1 =
        BinaryS16JointOrbitData.certificateLocalModel H
          (.cyclicFour W hpoint R) :=
      congrArg (BinaryS16JointOrbitData.certificateLocalModel H) hp
    let ho : q.1 = (data H hH).orbitIndex q :=
      (S16JointOrbitData.orbitIndex_eq_fst H hH q).symm
    let M := BinaryS16JointOrbitData.certificateLocalModel H
      (.cyclicFour W hpoint R)
    let D := BinaryS16JointOrbitData.ExactOrbitChart.transport H ho M.chart
    let T := FusionOrbitQuotientAxisTransport.transportData
      H W.point W.orbit_card (hpoint.trans ho)
      D.pointEquiv W.action D.image_eq
    (S16JointAxisRouting.positiveRouteC4
      H hH q.1 q.2 W hpoint R hp).axisSlot.sourceEquiv =
      ((BinaryS16JointAxisRouting.localModelActionEquivOfEq hmodel).trans
        T.E).trans R.certified.axisSlot.sourceEquiv := by
  rfl

theorem positiveRouteC4_sourceEquiv_direct
    (q : Σ o, Fin ((data H hH).multiplicity o))
    (W : BinaryS16CanonicalCarrierProfile.SmallOrbitWitness 4 H)
    (hpoint : Quotient.mk'' W.point = q.1)
    (R : BinaryCarrierS16TaggedPositiveRoutes.DegreeFourRoute W)
    (hp : profile H hH q.1 = .cyclicFour W hpoint R) :
    (S16JointAxisRouting.positiveRouteC4
      H hH q.1 q.2 W hpoint R hp).axisSlot.sourceEquiv =
      (BinaryS16JointAxisRouting.localModelActionEquivOfEq
        (congrArg (BinaryS16JointOrbitData.certificateLocalModel H) hp)).trans
          R.certified.axisSlot.sourceEquiv := by
  rw [positiveRouteC4_sourceEquiv H hH q W hpoint R hp]
  let ho : q.1 = (data H hH).orbitIndex q :=
    (S16JointOrbitData.orbitIndex_eq_fst H hH q).symm
  let C : BinaryS16JointOrbitData.ExactOrbitChart H
      (Quotient.mk'' W.point : OrbitProfileFromOrbits.Orbit H) (Fin 4)
      W.action :=
    ⟨FusionActualOrbitCharts.orbitEquiv H W.point W.orbit_card,
      BinaryS16JointOrbitData.smallWitness_image_eq H W⟩
  let D := BinaryS16JointOrbitData.ExactOrbitChart.transport H ho
    (BinaryS16JointOrbitData.certificateLocalModel H
      (.cyclicFour W hpoint R)).chart
  have hD : D = BinaryS16JointOrbitData.ExactOrbitChart.transport H
      (hpoint.trans ho) C := by
    simpa [D,C,BinaryS16JointOrbitData.certificateLocalModel] using!
      exactOrbitChart_transport_trans hpoint ho C
  have hT : (FusionOrbitQuotientAxisTransport.transportData
      H W.point W.orbit_card (hpoint.trans ho)
      D.pointEquiv W.action D.image_eq).E = MulEquiv.refl W.action := by
    rw [hD]
    exact transportedCanonicalTransportData_action
      H W.point W.orbit_card ((data H hH).orbitIndex q) (hpoint.trans ho)
  rw [hT]
  rfl

theorem positiveRouteC8_sourceEquiv
    (q : Σ o, Fin ((data H hH).multiplicity o))
    (W : BinaryDegreeEightNormalizerSaturatedDirect.OrbitWitness H)
    (hpoint : Quotient.mk'' W.point = q.1)
    (R : BinaryCarrierS16TaggedPositiveRoutes.DegreeEightRoute
      W.action W.axis)
    (hp : profile H hH q.1 = .carrier8 W hpoint R) :
    let hmodel : S16JointOrbitData.localModel H hH q.1 =
        BinaryS16JointOrbitData.certificateLocalModel H
          (.carrier8 W hpoint R) :=
      congrArg (BinaryS16JointOrbitData.certificateLocalModel H) hp
    let ho : q.1 = (data H hH).orbitIndex q :=
      (S16JointOrbitData.orbitIndex_eq_fst H hH q).symm
    let M := BinaryS16JointOrbitData.certificateLocalModel H
      (.carrier8 W hpoint R)
    let D := BinaryS16JointOrbitData.ExactOrbitChart.transport H ho M.chart
    let T := FusionOrbitQuotientAxisTransport.transportData
      H W.point W.orbit_card (hpoint.trans ho)
      D.pointEquiv W.action D.image_eq
    (S16JointAxisRouting.positiveRouteC8
      H hH q.1 q.2 W hpoint R hp).axisSlot.sourceEquiv =
      ((BinaryS16JointAxisRouting.localModelActionEquivOfEq hmodel).trans
        T.E).trans R.certified.axisSlot.sourceEquiv := by
  rfl

theorem positiveRouteC8_sourceEquiv_direct
    (q : Σ o, Fin ((data H hH).multiplicity o))
    (W : BinaryDegreeEightNormalizerSaturatedDirect.OrbitWitness H)
    (hpoint : Quotient.mk'' W.point = q.1)
    (R : BinaryCarrierS16TaggedPositiveRoutes.DegreeEightRoute
      W.action W.axis)
    (hp : profile H hH q.1 = .carrier8 W hpoint R) :
    (S16JointAxisRouting.positiveRouteC8
      H hH q.1 q.2 W hpoint R hp).axisSlot.sourceEquiv =
      (BinaryS16JointAxisRouting.localModelActionEquivOfEq
        (congrArg (BinaryS16JointOrbitData.certificateLocalModel H) hp)).trans
          R.certified.axisSlot.sourceEquiv := by
  rw [positiveRouteC8_sourceEquiv H hH q W hpoint R hp]
  let ho : q.1 = (data H hH).orbitIndex q :=
    (S16JointOrbitData.orbitIndex_eq_fst H hH q).symm
  let C : BinaryS16JointOrbitData.ExactOrbitChart H
      (Quotient.mk'' W.point : OrbitProfileFromOrbits.Orbit H) (Fin 8)
      W.action :=
    ⟨FusionActualOrbitCharts.orbitEquiv H W.point W.orbit_card,
      BinaryS16JointOrbitData.witnessEight_image_eq H W⟩
  let D := BinaryS16JointOrbitData.ExactOrbitChart.transport H ho
    (BinaryS16JointOrbitData.certificateLocalModel H
      (.carrier8 W hpoint R)).chart
  have hD : D = BinaryS16JointOrbitData.ExactOrbitChart.transport H
      (hpoint.trans ho) C := by
    simpa [D,C,BinaryS16JointOrbitData.certificateLocalModel] using!
      exactOrbitChart_transport_trans hpoint ho C
  have hT : (FusionOrbitQuotientAxisTransport.transportData
      H W.point W.orbit_card (hpoint.trans ho)
      D.pointEquiv W.action D.image_eq).E = MulEquiv.refl W.action := by
    rw [hD]
    exact transportedCanonicalTransportData_action
      H W.point W.orbit_card ((data H hH).orbitIndex q) (hpoint.trans ho)
  rw [hT]
  rfl

theorem positiveRouteC16_sourceEquiv
    (q : Σ o, Fin ((data H hH).multiplicity o))
    (W : BinaryDegree16PhysicalAnalyticClosure.OrbitWitness H)
    (hpoint : Quotient.mk'' W.point = q.1)
    (R : BinaryCarrierS16TaggedPositiveRoutes.DegreeSixteenRoute
      W.action W.axis)
    (hp : profile H hH q.1 = .carrier16 W hpoint R) :
    let hmodel : S16JointOrbitData.localModel H hH q.1 =
        BinaryS16JointOrbitData.certificateLocalModel H
          (.carrier16 W hpoint R) :=
      congrArg (BinaryS16JointOrbitData.certificateLocalModel H) hp
    let ho : q.1 = (data H hH).orbitIndex q :=
      (S16JointOrbitData.orbitIndex_eq_fst H hH q).symm
    let M := BinaryS16JointOrbitData.certificateLocalModel H
      (.carrier16 W hpoint R)
    let D := BinaryS16JointOrbitData.ExactOrbitChart.transport H ho M.chart
    let T := FusionOrbitQuotientAxisTransport.transportData
      H W.point W.orbit_card (hpoint.trans ho)
      D.pointEquiv W.action D.image_eq
    (S16JointAxisRouting.positiveRouteC16
      H hH q.1 q.2 W hpoint R hp).axisSlot.sourceEquiv =
      ((BinaryS16JointAxisRouting.localModelActionEquivOfEq hmodel).trans
        T.E).trans R.certified.axisSlot.sourceEquiv := by
  rfl

theorem positiveRouteC16_sourceEquiv_direct
    (q : Σ o, Fin ((data H hH).multiplicity o))
    (W : BinaryDegree16PhysicalAnalyticClosure.OrbitWitness H)
    (hpoint : Quotient.mk'' W.point = q.1)
    (R : BinaryCarrierS16TaggedPositiveRoutes.DegreeSixteenRoute
      W.action W.axis)
    (hp : profile H hH q.1 = .carrier16 W hpoint R) :
    (S16JointAxisRouting.positiveRouteC16
      H hH q.1 q.2 W hpoint R hp).axisSlot.sourceEquiv =
      (BinaryS16JointAxisRouting.localModelActionEquivOfEq
        (congrArg (BinaryS16JointOrbitData.certificateLocalModel H) hp)).trans
          R.certified.axisSlot.sourceEquiv := by
  rw [positiveRouteC16_sourceEquiv H hH q W hpoint R hp]
  let ho : q.1 = (data H hH).orbitIndex q :=
    (S16JointOrbitData.orbitIndex_eq_fst H hH q).symm
  let C : BinaryS16JointOrbitData.ExactOrbitChart H
      (Quotient.mk'' W.point : OrbitProfileFromOrbits.Orbit H) (Fin 16)
      W.action :=
    ⟨FusionActualOrbitCharts.orbitEquiv H W.point W.orbit_card,
      BinaryS16JointOrbitData.witnessSixteen_image_eq H W⟩
  let D := BinaryS16JointOrbitData.ExactOrbitChart.transport H ho
    (BinaryS16JointOrbitData.certificateLocalModel H
      (.carrier16 W hpoint R)).chart
  have hD : D = BinaryS16JointOrbitData.ExactOrbitChart.transport H
      (hpoint.trans ho) C := by
    simpa [D,C,BinaryS16JointOrbitData.certificateLocalModel] using!
      exactOrbitChart_transport_trans hpoint ho C
  have hT : (FusionOrbitQuotientAxisTransport.transportData
      H W.point W.orbit_card (hpoint.trans ho)
      D.pointEquiv W.action D.image_eq).E = MulEquiv.refl W.action := by
    rw [hD]
    exact transportedCanonicalTransportData_action
      H W.point W.orbit_card ((data H hH).orbitIndex q) (hpoint.trans ho)
  rw [hT]
  rfl

/-- Certificate-level identity-route naturality.  Both the source
isomorphism and the displayed-point chart come from the same certificate. -/
theorem routeCertificate_identity_action
    (q : Σ o, Fin ((data H hH).multiplicity o))
    (cert : OrbitCertificate H q.1)
    (hp : profile H hH q.1 = cert)
    (he : certificateProperKind cert = none) :
    let R := S16JointAxisRouting.routeCertificate H hH q cert hp
    let P := routeCertificate_identityPresentation H hH q cert hp he
    let E := BinaryS16JointAxisRouting.localModelActionEquivOfEq
      (congrArg (BinaryS16JointOrbitData.certificateLocalModel H) hp)
    ∀ (u : action H hH q.1)
      (z : (BinaryS16JointOrbitData.certificateLocalModel H cert).Points),
      certificateSlotChartExact H hH q cert hp
          (identitySlotAction P (R.axisSlot.sourceEquiv u)
            ((certificateSlotChartExact H hH q cert hp).symm z)) =
        ((E u :
          (BinaryS16JointOrbitData.certificateLocalModel H cert).action) :
            Equiv.Perm _ ) z := by
  cases cert with
  | c2 e himage =>
      dsimp only
      intro u z
      simp only [S16JointAxisRouting.routeCertificate]
      rw [criticalRouteC2_sourceEquiv H hH q e himage hp]
      simp [hp,identitySlotAction,
        BinaryS16JointAxisRouting.localModelActionEquivOfEq,Equiv.permCongr_apply,
        BinaryS16JointAxisRouting.criticalCertifiedSlot,
        BinaryCarrierCertifiedRetention.CertifiedSlot.ofCertificate,
        S16JointAxisRouting.routeCertificate,
        routeCertificate_identityPresentation,
        criticalRouteC2_identityPresentation,
        S16JointAxisRouting.criticalRouteC2,
        BinaryCarrierCertifiedRetention.CertifiedSlot.reindex,
        BinaryCarrierCertifiedRetention.CertifiedSlot.pullback,
        BinaryDegreeEightPhysicalAnalyticClosure.AxisSlot.pullback]
      exact oneCellAction_natural _ _ _
  | v4 e himage =>
      dsimp only
      intro u z
      simp only [S16JointAxisRouting.routeCertificate]
      rw [criticalRouteV4_sourceEquiv H hH q e himage hp]
      simp [hp,identitySlotAction,
        BinaryS16JointAxisRouting.localModelActionEquivOfEq,Equiv.permCongr_apply,
        BinaryS16JointAxisRouting.criticalCertifiedSlot,
        BinaryCarrierCertifiedRetention.CertifiedSlot.ofCertificate,
        S16JointAxisRouting.routeCertificate,
        routeCertificate_identityPresentation,
        criticalRouteV4_identityPresentation,
        S16JointAxisRouting.criticalRouteV4,
        BinaryCarrierCertifiedRetention.CertifiedSlot.reindex,
        BinaryCarrierCertifiedRetention.CertifiedSlot.pullback,
        BinaryDegreeEightPhysicalAnalyticClosure.AxisSlot.pullback]
      exact oneCellAction_natural _ _ _
  | d8 e himage =>
      dsimp only
      intro u z
      simp only [S16JointAxisRouting.routeCertificate]
      rw [criticalRouteD8_sourceEquiv H hH q e himage hp]
      simp [hp,identitySlotAction,
        BinaryS16JointAxisRouting.localModelActionEquivOfEq,Equiv.permCongr_apply,
        BinaryS16JointAxisRouting.criticalCertifiedSlot,
        BinaryCarrierCertifiedRetention.CertifiedSlot.ofCertificate,
        S16JointAxisRouting.routeCertificate,
        routeCertificate_identityPresentation,
        criticalRouteD8_identityPresentation,
        S16JointAxisRouting.criticalRouteD8,
        BinaryCarrierCertifiedRetention.CertifiedSlot.reindex,
        BinaryCarrierCertifiedRetention.CertifiedSlot.pullback,
        BinaryDegreeEightPhysicalAnalyticClosure.AxisSlot.pullback]
      exact oneCellAction_natural _ _ _
  | e8 e himage =>
      dsimp only
      intro u z
      simp only [S16JointAxisRouting.routeCertificate]
      rw [criticalRouteE8_sourceEquiv H hH q e himage hp]
      simp [hp,identitySlotAction,
        BinaryS16JointAxisRouting.localModelActionEquivOfEq,Equiv.permCongr_apply,
        BinaryS16JointAxisRouting.criticalCertifiedSlot,
        BinaryCarrierCertifiedRetention.CertifiedSlot.ofCertificate,
        S16JointAxisRouting.routeCertificate,
        routeCertificate_identityPresentation,
        criticalRouteE8_identityPresentation,
        S16JointAxisRouting.criticalRouteE8,
        BinaryCarrierCertifiedRetention.CertifiedSlot.reindex,
        BinaryCarrierCertifiedRetention.CertifiedSlot.pullback,
        BinaryDegreeEightPhysicalAnalyticClosure.AxisSlot.pullback]
      exact oneCellAction_natural _ _ _
  | cyclicFour W hpoint R =>
      dsimp only
      intro u z
      simp only [S16JointAxisRouting.routeCertificate]
      rw [positiveRouteC4_sourceEquiv_direct H hH q W hpoint R hp]
      change R.displayedPointEquiv
          (identitySlotAction (degreeFourRoute_identityPresentation R)
            (R.certified.axisSlot.sourceEquiv
              (BinaryS16JointAxisRouting.localModelActionEquivOfEq
                (congrArg
                  (BinaryS16JointOrbitData.certificateLocalModel H) hp) u))
            (R.displayedPointEquiv.symm z)) =
        ((BinaryS16JointAxisRouting.localModelActionEquivOfEq
          (congrArg (BinaryS16JointOrbitData.certificateLocalModel H) hp) u :
            W.action) : Equiv.Perm _) z
      exact degreeFourRoute_action H R _ z
  | carrier8 W hpoint R =>
      cases R with
      | base b hb t kind g hg =>
          dsimp only
          intro u z
          let R : BinaryCarrierS16TaggedPositiveRoutes.DegreeEightRoute
              W.action W.axis :=
            .base b hb t kind g hg
          have he' : degreeEightProperKind R.tag = none := by
            simpa [R, certificateProperKind] using! he
          simp only [S16JointAxisRouting.routeCertificate]
          rw [positiveRouteC8_sourceEquiv_direct H hH q W hpoint R hp]
          change R.displayedPointEquiv
              (identitySlotAction (degreeEightRoute_identityPresentation R he')
                (R.certified.axisSlot.sourceEquiv
                  (BinaryS16JointAxisRouting.localModelActionEquivOfEq
                    (congrArg
                      (BinaryS16JointOrbitData.certificateLocalModel H) hp) u))
                (R.displayedPointEquiv.symm z)) =
            ((BinaryS16JointAxisRouting.localModelActionEquivOfEq
              (congrArg (BinaryS16JointOrbitData.certificateLocalModel H) hp) u :
                W.action) : Equiv.Perm _) z
          exact degreeEightRoute_identity_action H R he' _ z
      | t16 i g hg source axis =>
          change (some Exceptional.t16 : Option Exceptional) = none at he
          contradiction
      | t20 i g hg source axis =>
          change (some Exceptional.t20 : Option Exceptional) = none at he
          contradiction
      | t21 i g hg source axis =>
          change (some Exceptional.t21 : Option Exceptional) = none at he
          contradiction
  | carrier16 W hpoint R =>
      cases R with
      | t1086 g hg owner physical =>
          change (some Exceptional.t1086 : Option Exceptional) = none at he
          contradiction
      | t1332 g hg row physical =>
          dsimp only
          intro u z
          let R : BinaryCarrierS16TaggedPositiveRoutes.DegreeSixteenRoute
              W.action W.axis :=
            .t1332 g hg row physical
          have he' : degreeSixteenProperKind R.tag = none := by
            simpa [R, certificateProperKind] using! he
          simp only [S16JointAxisRouting.routeCertificate]
          rw [positiveRouteC16_sourceEquiv_direct H hH q W hpoint R hp]
          change R.displayedPointEquiv
              (identitySlotAction (degreeSixteenRoute_identityPresentation R he')
                (R.certified.axisSlot.sourceEquiv
                  (BinaryS16JointAxisRouting.localModelActionEquivOfEq
                    (congrArg
                      (BinaryS16JointOrbitData.certificateLocalModel H) hp) u))
                (R.displayedPointEquiv.symm z)) =
            ((BinaryS16JointAxisRouting.localModelActionEquivOfEq
              (congrArg (BinaryS16JointOrbitData.certificateLocalModel H) hp) u :
                W.action) : Equiv.Perm _) z
          exact degreeSixteenRoute_identity_action H R he' _ z

/-- Identity-route naturality for the actual selected canonical route. -/
theorem axisRouting_identity_action
    (q : Σ o, Fin ((data H hH).multiplicity o))
    (he : properKindAt H hH q.1 = none) :
    let R := S16JointAxisRouting.axisRouting H hH q
    let P := axisRouting_identityPresentation_of_properKindAt_eq_none
      H hH q he
    ∀ (u : action H hH q.1) (z : Points H hH q.1),
      slotChart H hH q
          (identitySlotAction P (R.axisSlot.sourceEquiv u)
            ((slotChart H hH q).symm z)) = (u : Equiv.Perm _) z := by
  have he' : certificateProperKind (profile H hH q.1) = none := by
    simpa only [properKindAt_eq_certificateProperKind] using! he
  simpa only [S16JointAxisRouting.axisRouting,
    axisRouting_identityPresentation_of_properKindAt_eq_none,
    certificateSlotChartExact_selected,
    S16JointOrbitData.localModel,
    S16JointOrbitData.action] using!
      routeCertificate_identity_action H hH q (profile H hH q.1) rfl he'

end SymmetricSubgroupAsymptotics.OrderMoments.S16RouteActionNaturality

end
