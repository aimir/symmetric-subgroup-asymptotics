module

public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierS16TaggedRoutePointCharts
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16JointCertifiedWord
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16FusionNaturalPointChart

@[expose] public section

/-!
# The fusion-natural point chart of the joint S16 word

This is the carrier-sector copy of `BinaryS16FusionNaturalPointChart`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16FusionNaturalPointChart`.

The joint certified word is indexed by the literal orbits of the original
subgroup.  Its positive route packages retain an exact chart from the points
displayed by the route back to the source action, while its critical routes
display one identity cell.  These local charts assemble to one chart from the
completed carrier mixture onto the original ambient labels.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16FusionNaturalPointChart

open SymmetricSubgroupAsymptotics.BinaryS16FusionNaturalPointChart hiding Occurrence assemble certificateSlotChart certificateSlotChartExact certificateSlotChartExact_c2 certificateSlotChartExact_carrier16 certificateSlotChartExact_carrier8 certificateSlotChartExact_cyclicFour certificateSlotChartExact_d8 certificateSlotChartExact_e8 certificateSlotChartExact_selected certificateSlotChartExact_v4 pointChart routeSlot routeSlot_eq_of_profile slotChart slotChart_trans_localChart_apply_c2 slotChart_trans_localChart_apply_cyclicFour slotChart_trans_localChart_apply_d8 slotChart_trans_localChart_apply_e8 slotChart_trans_localChart_apply_v4 slotChart_trans_localChart_eq_carrier16 slotChart_trans_localChart_eq_carrier8 slotChart_trans_localChart_eq_of_profile
export SymmetricSubgroupAsymptotics.BinaryS16FusionNaturalPointChart (RoutedDisplayedPoints finOneSigma oneCellPointEquiv oneCellPointEquiv_apply oneCellPointEquiv_symm_apply routedCellCast routedColor_eq routedDisplayedPointsCast routedDisplayedPointsCast_apply)

open SymmetricSubgroupAsymptotics
open BinaryCarrierCanonicalCertifiedWord
open BinaryCarrierCellProfile
open BinaryCarrierFusionNaturalPointChart
open BinaryCarrierParameterProfiles
open BinaryCarrierProfileTransport
open BinaryCarrierS16TaggedPositiveRoutes
open BinaryCarrierWordClosure
open SymmetricSubgroupAsymptotics.BinaryS16CanonicalCarrierProfile hiding HasPositiveSupport ResidualSector checkedProfile checked_hasPositiveSupport_or_allCritical checked_hasPositiveSupport_or_isEvenCritical exists_realization hasPositiveSupport_or_allCritical hasPositiveSupport_or_isEvenCritical profile profile_realizes
open S16CanonicalCarrierProfile
open SymmetricSubgroupAsymptotics.BinaryS16DirectCertifiedOrbitProfile hiding orbitCertificate_nonempty profile profileColor profile_realizes
open S16DirectCertifiedOrbitProfile
variable {N : ℕ}
variable (H : Subgroup (Equiv.Perm (Fin (2 * N))))
variable (hH : ResidualSector H)

abbrev Occurrence :=
  Σ o, Fin ((S16JointOrbitData.data H hH).multiplicity o)

abbrev routeSlot (q : Occurrence H hH) :=
  ((S16JointAxisRouting.axisRouting H hH q).axisSlot).slot

/-- `Equiv.uniqueSigma` does not change the second coordinate when the
dependent family is actually constant. -/
private theorem uniqueSigma_const_apply {A B : Type} [Unique A]
    (z : Σ _ : A, B) :
    Equiv.uniqueSigma (fun _ : A => B) z = z.2 := by
  rcases z with ⟨a,b⟩
  have ha : a = default := Unique.eq_default a
  cases ha
  rfl

/-- The point chart attached to an explicitly supplied certificate.  Both
the route and the local point type reduce by the same certificate case. -/
def certificateSlotChart
    (q : Occurrence H hH) (C : OrbitCertificate H q.1)
    (hp : profile H hH q.1 = C) :
    RoutedDisplayedPoints
        (S16JointAxisRouting.routeCertificate
          H hH q C hp).axisSlot.slot ≃
      (BinaryS16JointOrbitData.certificateLocalModel H C).Points := by
  cases C with
  | c2 e he =>
      unfold S16JointAxisRouting.routeCertificate
      simp only
      unfold S16JointAxisRouting.criticalRouteC2
      simp
      change (Σ _ : Fin 1, criticalActionPoints .c2) ≃
        criticalActionPoints .c2
      exact finOneSigma _
  | v4 e he =>
      unfold S16JointAxisRouting.routeCertificate
      simp only
      unfold S16JointAxisRouting.criticalRouteV4
      simp
      change (Σ _ : Fin 1, criticalActionPoints .v4) ≃
        criticalActionPoints .v4
      exact finOneSigma _
  | d8 e he =>
      unfold S16JointAxisRouting.routeCertificate
      simp only
      unfold S16JointAxisRouting.criticalRouteD8
      simp
      change (Σ _ : Fin 1, criticalActionPoints .d8) ≃
        criticalActionPoints .d8
      exact finOneSigma _
  | e8 e he =>
      unfold S16JointAxisRouting.routeCertificate
      simp only
      unfold S16JointAxisRouting.criticalRouteE8
      simp
      change (Σ _ : Fin 1, criticalActionPoints .e8) ≃
        criticalActionPoints .e8
      exact finOneSigma _
  | cyclicFour W hpoint R =>
      unfold S16JointAxisRouting.routeCertificate
      simp only
      unfold S16JointAxisRouting.positiveRouteC4
      simp
      change RoutedDisplayedPoints R.certified.axisSlot.slot ≃ Fin 4
      exact R.displayedPointEquiv
  | carrier8 W hpoint R =>
      unfold S16JointAxisRouting.routeCertificate
      simp only
      unfold S16JointAxisRouting.positiveRouteC8
      simp
      change RoutedDisplayedPoints R.certified.axisSlot.slot ≃ Fin 8
      exact R.displayedPointEquiv
  | carrier16 W hpoint R =>
      unfold S16JointAxisRouting.routeCertificate
      simp only
      unfold S16JointAxisRouting.positiveRouteC16
      simp
      change RoutedDisplayedPoints R.certified.axisSlot.slot ≃ Fin 16
      exact R.displayedPointEquiv

/-- Public certificate-level form of the routed displayed-point chart.  This
lets semantic naturality be proved by induction on the same certificate,
without first transporting through the opaque selected profile. -/
def certificateSlotChartExact
    (q : Occurrence H hH) (C : OrbitCertificate H q.1)
    (hp : profile H hH q.1 = C) :
    RoutedDisplayedPoints
        (S16JointAxisRouting.routeCertificate
          H hH q C hp).axisSlot.slot ≃
      (BinaryS16JointOrbitData.certificateLocalModel H C).Points :=
  certificateSlotChart H hH q C hp

@[simp] theorem certificateSlotChartExact_c2
    (q : Occurrence H hH)
    (e : criticalActionPoints .c2 ≃ q.1.orbit)
    (he : relabelSubgroup e (criticalActionSubgroup .c2) =
      OrbitProfileFromOrbits.orbitImage H q.1)
    (hp : profile H hH q.1 = OrbitCertificate.c2 e he) :
    certificateSlotChartExact H hH q (OrbitCertificate.c2 e he) hp =
      oneCellPointEquiv (criticalActionPoints .c2) := rfl

@[simp] theorem certificateSlotChartExact_v4
    (q : Occurrence H hH)
    (e : criticalActionPoints .v4 ≃ q.1.orbit)
    (he : relabelSubgroup e (criticalActionSubgroup .v4) =
      OrbitProfileFromOrbits.orbitImage H q.1)
    (hp : profile H hH q.1 = OrbitCertificate.v4 e he) :
    certificateSlotChartExact H hH q (OrbitCertificate.v4 e he) hp =
      oneCellPointEquiv (criticalActionPoints .v4) := rfl

@[simp] theorem certificateSlotChartExact_d8
    (q : Occurrence H hH)
    (e : criticalActionPoints .d8 ≃ q.1.orbit)
    (he : relabelSubgroup e (criticalActionSubgroup .d8) =
      OrbitProfileFromOrbits.orbitImage H q.1)
    (hp : profile H hH q.1 = OrbitCertificate.d8 e he) :
    certificateSlotChartExact H hH q (OrbitCertificate.d8 e he) hp =
      oneCellPointEquiv (criticalActionPoints .d8) := rfl

@[simp] theorem certificateSlotChartExact_e8
    (q : Occurrence H hH)
    (e : criticalActionPoints .e8 ≃ q.1.orbit)
    (he : relabelSubgroup e (criticalActionSubgroup .e8) =
      OrbitProfileFromOrbits.orbitImage H q.1)
    (hp : profile H hH q.1 = OrbitCertificate.e8 e he) :
    certificateSlotChartExact H hH q (OrbitCertificate.e8 e he) hp =
      oneCellPointEquiv (criticalActionPoints .e8) := rfl

@[simp] theorem certificateSlotChartExact_cyclicFour
    (q : Occurrence H hH)
    (W : BinaryS16CanonicalCarrierProfile.SmallOrbitWitness 4 H)
    (hpoint : Quotient.mk'' W.point = q.1)
    (R : BinaryCarrierS16TaggedPositiveRoutes.DegreeFourRoute W)
    (hp : profile H hH q.1 = OrbitCertificate.cyclicFour W hpoint R) :
    certificateSlotChartExact H hH q
      (OrbitCertificate.cyclicFour W hpoint R) hp = R.displayedPointEquiv := rfl

@[simp] theorem certificateSlotChartExact_carrier8
    (q : Occurrence H hH)
    (W : BinaryDegreeEightNormalizerSaturatedDirect.OrbitWitness H)
    (hpoint : Quotient.mk'' W.point = q.1)
    (R : BinaryCarrierS16TaggedPositiveRoutes.DegreeEightRoute W.action W.axis)
    (hp : profile H hH q.1 = OrbitCertificate.carrier8 W hpoint R) :
    certificateSlotChartExact H hH q
      (OrbitCertificate.carrier8 W hpoint R) hp = R.displayedPointEquiv := rfl

@[simp] theorem certificateSlotChartExact_carrier16
    (q : Occurrence H hH)
    (W : BinaryDegree16PhysicalAnalyticClosure.OrbitWitness H)
    (hpoint : Quotient.mk'' W.point = q.1)
    (R : BinaryCarrierS16TaggedPositiveRoutes.DegreeSixteenRoute W.action W.axis)
    (hp : profile H hH q.1 = OrbitCertificate.carrier16 W hpoint R) :
    certificateSlotChartExact H hH q
      (OrbitCertificate.carrier16 W hpoint R) hp = R.displayedPointEquiv := rfl

/-- The displayed points of one routed occurrence, on the source labels of
the exact local action selected by the same orbit certificate. -/
def slotChart (q : Occurrence H hH) :
    (Σ c : (routeSlot H hH q).Cells,
      mixturePoints ((routeSlot H hH q).color c)) ≃
        S16JointOrbitData.Points H hH q.1 := by
  exact certificateSlotChart H hH q (profile H hH q.1) rfl

@[simp] theorem certificateSlotChartExact_selected
    (q : Occurrence H hH) :
    certificateSlotChartExact H hH q (profile H hH q.1) rfl =
      slotChart H hH q := rfl

/-- Replace the selected certificate by an equal explicit certificate at the
level of routed slots.  The slot itself is independent of the equality
witness, so ordinary equality induction suffices here. -/
theorem routeSlot_eq_of_profile
    (q : Occurrence H hH) (D : OrbitCertificate H q.1)
    (hp : profile H hH q.1 = D) :
    routeSlot H hH q =
      (S16JointAxisRouting.routeCertificate H hH q D hp).axisSlot.slot := by
  unfold routeSlot S16JointAxisRouting.axisRouting
  cases hp
  rfl

/-- Stable computation rule for the private certificate dispatcher.  After
the domain is cast along `routeSlot_eq_of_profile`, the selected routed chart
followed by the selected local orbit chart is exactly the corresponding
explicit-certificate chart. -/
theorem slotChart_trans_localChart_eq_of_profile
    (q : Occurrence H hH) (D : OrbitCertificate H q.1)
    (hp : profile H hH q.1 = D) :
    (slotChart H hH q).trans
        (S16JointOrbitData.localModel H hH q.1).chart.pointEquiv =
      (routedDisplayedPointsCast
          (routeSlot_eq_of_profile H hH q D hp)).trans
        ((certificateSlotChart H hH q D hp).trans
          (BinaryS16JointOrbitData.certificateLocalModel H D).chart.pointEquiv) := by
  cases hp
  rfl

/-- Pointwise computation of the fusion-natural chart on a critical C2
route.  Keeping the equality of route colors as an argument makes this
statement stable under the opaque choice used by `profile`. -/
theorem slotChart_trans_localChart_apply_c2
    (q : Occurrence H hH)
    (e : criticalActionPoints .c2 ≃ q.1.orbit)
    (he : relabelSubgroup e (criticalActionSubgroup .c2) =
      OrbitProfileFromOrbits.orbitImage H q.1)
    (hp : profile H hH q.1 = OrbitCertificate.c2 e he)
    (c : (routeSlot H hH q).Cells)
    (hc : (routeSlot H hH q).color c = .inl .c2)
    (y : mixturePoints ((routeSlot H hH q).color c)) :
    ((slotChart H hH q).trans
        (S16JointOrbitData.localModel H hH q.1).chart.pointEquiv)
        ⟨c,y⟩ =
      e (Equiv.cast (congrArg mixturePoints hc) y) := by
  rw [slotChart_trans_localChart_eq_of_profile H hH q
    (OrbitCertificate.c2 e he) hp]
  simp only [Equiv.trans_apply]
  rw [routedDisplayedPointsCast_apply]
  unfold certificateSlotChart finOneSigma
  unfold BinaryS16JointOrbitData.certificateLocalModel
  simp only [Equiv.coe_fn_mk]
  congr 1

/-- Pointwise computation of the fusion-natural chart on a critical V4
route. -/
theorem slotChart_trans_localChart_apply_v4
    (q : Occurrence H hH)
    (e : criticalActionPoints .v4 ≃ q.1.orbit)
    (he : relabelSubgroup e (criticalActionSubgroup .v4) =
      OrbitProfileFromOrbits.orbitImage H q.1)
    (hp : profile H hH q.1 = OrbitCertificate.v4 e he)
    (c : (routeSlot H hH q).Cells)
    (hc : (routeSlot H hH q).color c = .inl .v4)
    (y : mixturePoints ((routeSlot H hH q).color c)) :
    ((slotChart H hH q).trans
        (S16JointOrbitData.localModel H hH q.1).chart.pointEquiv)
        ⟨c,y⟩ =
      e (Equiv.cast (congrArg mixturePoints hc) y) := by
  rw [slotChart_trans_localChart_eq_of_profile H hH q
    (OrbitCertificate.v4 e he) hp]
  simp only [Equiv.trans_apply]
  rw [routedDisplayedPointsCast_apply]
  unfold certificateSlotChart finOneSigma
  unfold BinaryS16JointOrbitData.certificateLocalModel
  simp only [Equiv.coe_fn_mk]
  congr 1

/-- Pointwise computation of the fusion-natural chart on a critical D8
route. -/
theorem slotChart_trans_localChart_apply_d8
    (q : Occurrence H hH)
    (e : criticalActionPoints .d8 ≃ q.1.orbit)
    (he : relabelSubgroup e (criticalActionSubgroup .d8) =
      OrbitProfileFromOrbits.orbitImage H q.1)
    (hp : profile H hH q.1 = OrbitCertificate.d8 e he)
    (c : (routeSlot H hH q).Cells)
    (hc : (routeSlot H hH q).color c = .inl .d8)
    (y : mixturePoints ((routeSlot H hH q).color c)) :
    ((slotChart H hH q).trans
        (S16JointOrbitData.localModel H hH q.1).chart.pointEquiv)
        ⟨c,y⟩ =
      e (Equiv.cast (congrArg mixturePoints hc) y) := by
  rw [slotChart_trans_localChart_eq_of_profile H hH q
    (OrbitCertificate.d8 e he) hp]
  simp only [Equiv.trans_apply]
  rw [routedDisplayedPointsCast_apply]
  unfold certificateSlotChart finOneSigma
  unfold BinaryS16JointOrbitData.certificateLocalModel
  simp only [Equiv.coe_fn_mk]
  congr 1

/-- Pointwise computation of the fusion-natural chart on a critical E8
route. -/
theorem slotChart_trans_localChart_apply_e8
    (q : Occurrence H hH)
    (e : criticalActionPoints .e8 ≃ q.1.orbit)
    (he : relabelSubgroup e (criticalActionSubgroup .e8) =
      OrbitProfileFromOrbits.orbitImage H q.1)
    (hp : profile H hH q.1 = OrbitCertificate.e8 e he)
    (c : (routeSlot H hH q).Cells)
    (hc : (routeSlot H hH q).color c = .inl .e8)
    (y : mixturePoints ((routeSlot H hH q).color c)) :
    ((slotChart H hH q).trans
        (S16JointOrbitData.localModel H hH q.1).chart.pointEquiv)
        ⟨c,y⟩ =
      e (Equiv.cast (congrArg mixturePoints hc) y) := by
  rw [slotChart_trans_localChart_eq_of_profile H hH q
    (OrbitCertificate.e8 e he) hp]
  simp only [Equiv.trans_apply]
  rw [routedDisplayedPointsCast_apply]
  unfold certificateSlotChart finOneSigma
  unfold BinaryS16JointOrbitData.certificateLocalModel
  simp only [Equiv.coe_fn_mk]
  congr 1

/-- Pointwise computation of the fusion-natural chart on the one-cell
positive cyclic-four route. -/
theorem slotChart_trans_localChart_apply_cyclicFour
    (q : Occurrence H hH)
    (W : BinaryS16CanonicalCarrierProfile.SmallOrbitWitness 4 H)
    (hpoint : Quotient.mk'' W.point = q.1)
    (R : BinaryCarrierS16TaggedPositiveRoutes.DegreeFourRoute W)
    (hp : profile H hH q.1 = OrbitCertificate.cyclicFour W hpoint R)
    (c : (routeSlot H hH q).Cells)
    (hc : (routeSlot H hH q).color c = .inr none)
    (y : mixturePoints ((routeSlot H hH q).color c)) :
    ((slotChart H hH q).trans
        (S16JointOrbitData.localModel H hH q.1).chart.pointEquiv)
        ⟨c,y⟩ =
      (BinaryS16JointOrbitData.certificateLocalModel H
          (OrbitCertificate.cyclicFour W hpoint R)).chart.pointEquiv
        (R.e (Equiv.cast (congrArg mixturePoints hc) y)) := by
  rw [slotChart_trans_localChart_eq_of_profile H hH q
    (OrbitCertificate.cyclicFour W hpoint R) hp]
  simp only [Equiv.trans_apply]
  rw [routedDisplayedPointsCast_apply]
  cases R with
  | mk e action_eq =>
      simp only [certificateSlotChart,
        BinaryCarrierS16TaggedPositiveRoutes.DegreeFourRoute.displayedPointEquiv,
        BinaryS16JointOrbitData.certificateLocalModel]
      apply congrArg
        (BinaryS16JointOrbitData.certificateLocalModel H
          (OrbitCertificate.cyclicFour W hpoint
            { e := e, action_eq := action_eq })).chart.pointEquiv
      change e ((Equiv.uniqueSigma
        (fun _ : Fin 1 => mixturePoints (.inr none))) ⟨_,_⟩) = e _
      apply congrArg e
      have hcertslot :
          (S16JointAxisRouting.routeCertificate H hH q
              (OrbitCertificate.cyclicFour W hpoint
                { e := e, action_eq := action_eq }) hp).axisSlot.slot =
            ({ e := e, action_eq := action_eq } :
              BinaryCarrierS16TaggedPositiveRoutes.DegreeFourRoute W).certified.axisSlot.slot := by
        unfold S16JointAxisRouting.routeCertificate
        simp only
        exact S16JointAxisRouting.positiveRouteC4_axisSlot_slot
          H hH q.1 q.2 W hpoint
            { e := e, action_eq := action_eq } hp
      letI : Unique
          (S16JointAxisRouting.routeCertificate H hH q
              (OrbitCertificate.cyclicFour W hpoint
                { e := e, action_eq := action_eq }) hp).axisSlot.slot.Cells := by
        rw [hcertslot]
        unfold BinaryCarrierS16TaggedPositiveRoutes.DegreeFourRoute.certified
        unfold BinaryCarrierCertifiedRetention.CertifiedPositiveAxisSlot.ofCertificate
        unfold BinaryS16CanonicalCarrierProfile.SmallOrbitWitness.quotientIdentityAxisSlot
        unfold BinaryCarrierMenuSlots.quotientIdentitySlot
        unfold BinaryCarrierMenuSlots.identitySlot
        unfold BinaryCarrierCertifiedRetention.CertifiedSlot.ofCertificate
        dsimp
        infer_instance
      rw [uniqueSigma_const_apply]
      rfl

/-- Stable equivalence-level computation on a positive degree-eight route.
The routed displayed chart is exactly the chart retained by the same
Type-valued route certificate, followed by its literal source-orbit chart. -/
theorem slotChart_trans_localChart_eq_carrier8
    (q : Occurrence H hH)
    (W : BinaryDegreeEightNormalizerSaturatedDirect.OrbitWitness H)
    (hpoint : Quotient.mk'' W.point = q.1)
    (R : BinaryCarrierS16TaggedPositiveRoutes.DegreeEightRoute W.action W.axis)
    (hp : profile H hH q.1 = OrbitCertificate.carrier8 W hpoint R) :
    (slotChart H hH q).trans
        (S16JointOrbitData.localModel H hH q.1).chart.pointEquiv =
      (routedDisplayedPointsCast
          (routeSlot_eq_of_profile H hH q
            (OrbitCertificate.carrier8 W hpoint R) hp)).trans
        (R.displayedPointEquiv.trans
          (BinaryS16JointOrbitData.certificateLocalModel H
            (OrbitCertificate.carrier8 W hpoint R)).chart.pointEquiv) := by
  simpa only [certificateSlotChart] using!
    slotChart_trans_localChart_eq_of_profile H hH q
      (OrbitCertificate.carrier8 W hpoint R) hp

/-- Degree-sixteen analogue of the preceding exact chart computation.  It
includes the four-cell proper `16T1086` carrier without splitting it. -/
theorem slotChart_trans_localChart_eq_carrier16
    (q : Occurrence H hH)
    (W : BinaryDegree16PhysicalAnalyticClosure.OrbitWitness H)
    (hpoint : Quotient.mk'' W.point = q.1)
    (R : BinaryCarrierS16TaggedPositiveRoutes.DegreeSixteenRoute W.action W.axis)
    (hp : profile H hH q.1 = OrbitCertificate.carrier16 W hpoint R) :
    (slotChart H hH q).trans
        (S16JointOrbitData.localModel H hH q.1).chart.pointEquiv =
      (routedDisplayedPointsCast
          (routeSlot_eq_of_profile H hH q
            (OrbitCertificate.carrier16 W hpoint R) hp)).trans
        (R.displayedPointEquiv.trans
          (BinaryS16JointOrbitData.certificateLocalModel H
            (OrbitCertificate.carrier16 W hpoint R)).chart.pointEquiv) := by
  simpa only [certificateSlotChart] using!
    slotChart_trans_localChart_eq_of_profile H hH q
      (OrbitCertificate.carrier16 W hpoint R) hp

/-- The local source actions, grouped by literal occurrence, assemble by the
canonical simultaneous orbit chart onto the original ambient labels. -/
def assemble :
    (Σ q : Occurrence H hH,
      S16JointOrbitData.Points H hH q.1) ≃ Fin (2 * N) :=
  (profilePointEquivOccurrencePoint
      (S16JointOrbitData.Points H hH)
      (S16JointOrbitData.data H hH).multiplicity).symm.trans
    (S16JointOrbitData.data H hH).chart

/-- The completed mixture selected by the exact joint word, on the original
labels of the subgroup rather than on a canonical `Fin` chart. -/
def pointChart :
    OrbitProfilePoints mixturePoints
      (profileMultiplicity
        (criticalRank
          (BinaryCarrierWordClosure.cells (routeSlot H hH))
          (BinaryCarrierWordClosure.colors (routeSlot H hH)))
        (cyclicMultiplicity
          (BinaryCarrierWordClosure.cells (routeSlot H hH))
          (BinaryCarrierWordClosure.colors (routeSlot H hH)))
        (carrierScale
          (BinaryCarrierWordClosure.cells (routeSlot H hH))
          (BinaryCarrierWordClosure.colors (routeSlot H hH)))
        (BinaryCarrierCellProfile.index
          (BinaryCarrierWordClosure.cells (routeSlot H hH))
          (BinaryCarrierWordClosure.colors (routeSlot H hH)))) ≃ Fin (2 * N) :=
  BinaryCarrierFusionNaturalPointChart.pointChart
    (routeSlot H hH)
    (fun q : Occurrence H hH => S16JointOrbitData.Points H hH q.1)
    (slotChart H hH)
    (assemble H hH)

end SymmetricSubgroupAsymptotics.OrderMoments.S16FusionNaturalPointChart

end
