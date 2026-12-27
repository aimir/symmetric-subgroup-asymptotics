module

public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16CanonicalMixedBlockTable
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16JointAxisRouting
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16RouteSlotSkeleton

@[expose] public section

/-!
# The four fixed proper-carrier skeletons in the S16 word

This is the carrier-sector copy of `BinaryS16RouteSlotSkeleton`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16RouteSlotSkeleton`.

Most S16 routes are quotient-identity slots.  Their displayed carrier is the
one-cell full carrier and only their quotient kernel varies with the source
axis.  Exactly four route tags use a proper replacement carrier: the three
exceptional degree-eight tags and `16T1086`.  This file extracts that finite
skeleton directly from the mixed record.

The proper slots are literal values of `BinaryCarrierMenuSlots.exceptionalSlot`;
all conjugacy, canonical-axis transport, and proof-valued owner data disappear
before this projection.  This is the fixed-carrier input for the final
cross-variable reconstruction theorem.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16RouteSlotSkeleton

open SymmetricSubgroupAsymptotics.BinaryS16RouteSlotSkeleton hiding axisRouting_identityPresentation_of_properKindAt_eq_none axisRouting_proper_or_identity axisRouting_proper_or_noProper criticalRouteC2_identityPresentation criticalRouteD8_identityPresentation criticalRouteE8_identityPresentation criticalRouteV4_identityPresentation positiveRouteC16_slot_eq_exceptional positiveRouteC8_slot_eq_exceptional properKindAt properKindAt_eq_certificateProperKind routeCertificate_identityPresentation routeCertificate_slot_eq_exceptional
export SymmetricSubgroupAsymptotics.BinaryS16RouteSlotSkeleton (IdentityPresentation certificateProperKind degreeEightProperKind degreeEightRoute_identityPresentation degreeEightRoute_slot_eq_exceptional degreeFourRoute_identityPresentation degreeSixteenProperKind degreeSixteenRoute_identityPresentation degreeSixteenRoute_slot_eq_exceptional properKind)

open SymmetricSubgroupAsymptotics
open BinaryCarrierCanonicalOrbitPhysicalEncoding
open BinaryCarrierMenuSlots
open BinaryCarrierProfileTransport
open BinaryCarrierS16TaggedPositiveRoutes
open BinaryCarrierWordClosure
open BinaryDegreeEightBaseRoutes
open BinaryDegreeEightPhysicalAnalyticClosure
open BinaryDegreeEightPhysicalDecoration
open BinaryDegreeEightSixteenPhysicalDecoration
open SymmetricSubgroupAsymptotics.BinaryS16DirectCertifiedOrbitProfile hiding orbitCertificate_nonempty profile profileColor profile_realizes
open S16DirectCertifiedOrbitProfile
open SymmetricSubgroupAsymptotics.BinaryS16JointOrbitData hiding AxisRouting HasPositiveOrbit Points action data fiberEquivPUnit hasPositiveOrbit_iff_oldSupport_pos hasPositiveOrbit_or_allCritical hasPositiveOrbit_or_isEvenCritical localModel multiplicity_eq_one multiplicity_oldSupport_sum multiplicity_parameter_sum occurrence_oldSupport_sum occurrence_parameter_sum oldSupport oldSupportAt oldSupport_le_halfDegree orbitIndex_eq_fst parameter parameter_sum pointsFintype two_mul_parameter_eq_orbit_card
open S16JointOrbitData
/-! ## Access through the canonical S16 axis routing -/

variable {n : ℕ}
variable (H : Subgroup (Equiv.Perm (Fin n)))
variable (hH : S16CanonicalCarrierProfile.ResidualSector H)

/-- A critical C2 route is a quotient-identity slot.  The axis is written in
the certificate's fixed C2 action coordinates; canonical-axis pullback changes
only the `AxisSlot.sourceEquiv`, not this literal slot. -/
def criticalRouteC2_identityPresentation
    (o : OrbitProfileFromOrbits.Orbit H)
    (j : Fin ((data H hH).multiplicity o))
    (e : criticalActionPoints .c2 ≃ o.orbit)
    (he : relabelSubgroup e (criticalActionSubgroup .c2) =
      OrbitProfileFromOrbits.orbitImage H o)
    (hp : profile H hH o = .c2 e he) :
    IdentityPresentation
      (S16JointAxisRouting.criticalRouteC2
        H hH o j e he hp).axisSlot.slot := by
  let N := CanonicalOrbitWord.axis
    (S16JointOrbitData.Points H hH)
    (S16JointOrbitData.action H hH) H
    (S16JointOrbitData.data H hH) ⟨o,j⟩
  have hN : N.Normal := CanonicalOrbitWord.axis_normal
    (S16JointOrbitData.Points H hH)
    (S16JointOrbitData.action H hH) H
    (S16JointOrbitData.data H hH) ⟨o,j⟩
  have hmodel : S16JointOrbitData.localModel H hH o =
      BinaryS16JointOrbitData.certificateLocalModel H (.c2 e he) := by
    unfold S16JointOrbitData.localModel
    exact congrArg
      (fun C => BinaryS16JointOrbitData.certificateLocalModel H C) hp
  let E := BinaryS16JointAxisRouting.localModelActionEquivOfEq hmodel
  let M := N.map E.toMonoidHom
  have hM : M.Normal := Subgroup.Normal.map hN E.toMonoidHom E.surjective
  refine ⟨.inl .c2,M,hM,?_⟩
  unfold S16JointAxisRouting.criticalRouteC2
  change @quotientIdentitySlot (.inl .c2) (N.map E.toMonoidHom) hM =
    @quotientIdentitySlot (.inl .c2) M hM
  rfl

/-- Critical V4 routes have the same literal identity-slot form. -/
def criticalRouteV4_identityPresentation
    (o : OrbitProfileFromOrbits.Orbit H)
    (j : Fin ((data H hH).multiplicity o))
    (e : criticalActionPoints .v4 ≃ o.orbit)
    (he : relabelSubgroup e (criticalActionSubgroup .v4) =
      OrbitProfileFromOrbits.orbitImage H o)
    (hp : profile H hH o = .v4 e he) :
    IdentityPresentation
      (S16JointAxisRouting.criticalRouteV4
        H hH o j e he hp).axisSlot.slot := by
  let N := CanonicalOrbitWord.axis
    (S16JointOrbitData.Points H hH)
    (S16JointOrbitData.action H hH) H
    (S16JointOrbitData.data H hH) ⟨o,j⟩
  have hN : N.Normal := CanonicalOrbitWord.axis_normal
    (S16JointOrbitData.Points H hH)
    (S16JointOrbitData.action H hH) H
    (S16JointOrbitData.data H hH) ⟨o,j⟩
  have hmodel : S16JointOrbitData.localModel H hH o =
      BinaryS16JointOrbitData.certificateLocalModel H (.v4 e he) := by
    unfold S16JointOrbitData.localModel
    exact congrArg
      (fun C => BinaryS16JointOrbitData.certificateLocalModel H C) hp
  let E := BinaryS16JointAxisRouting.localModelActionEquivOfEq hmodel
  let M := N.map E.toMonoidHom
  have hM : M.Normal := Subgroup.Normal.map hN E.toMonoidHom E.surjective
  refine ⟨.inl .v4,M,hM,?_⟩
  unfold S16JointAxisRouting.criticalRouteV4
  change @quotientIdentitySlot (.inl .v4) (N.map E.toMonoidHom) hM =
    @quotientIdentitySlot (.inl .v4) M hM
  rfl

/-- Critical D8 routes have the same literal identity-slot form. -/
def criticalRouteD8_identityPresentation
    (o : OrbitProfileFromOrbits.Orbit H)
    (j : Fin ((data H hH).multiplicity o))
    (e : criticalActionPoints .d8 ≃ o.orbit)
    (he : relabelSubgroup e (criticalActionSubgroup .d8) =
      OrbitProfileFromOrbits.orbitImage H o)
    (hp : profile H hH o = .d8 e he) :
    IdentityPresentation
      (S16JointAxisRouting.criticalRouteD8
        H hH o j e he hp).axisSlot.slot := by
  let N := CanonicalOrbitWord.axis
    (S16JointOrbitData.Points H hH)
    (S16JointOrbitData.action H hH) H
    (S16JointOrbitData.data H hH) ⟨o,j⟩
  have hN : N.Normal := CanonicalOrbitWord.axis_normal
    (S16JointOrbitData.Points H hH)
    (S16JointOrbitData.action H hH) H
    (S16JointOrbitData.data H hH) ⟨o,j⟩
  have hmodel : S16JointOrbitData.localModel H hH o =
      BinaryS16JointOrbitData.certificateLocalModel H (.d8 e he) := by
    unfold S16JointOrbitData.localModel
    exact congrArg
      (fun C => BinaryS16JointOrbitData.certificateLocalModel H C) hp
  let E := BinaryS16JointAxisRouting.localModelActionEquivOfEq hmodel
  let M := N.map E.toMonoidHom
  have hM : M.Normal := Subgroup.Normal.map hN E.toMonoidHom E.surjective
  refine ⟨.inl .d8,M,hM,?_⟩
  unfold S16JointAxisRouting.criticalRouteD8
  change @quotientIdentitySlot (.inl .d8) (N.map E.toMonoidHom) hM =
    @quotientIdentitySlot (.inl .d8) M hM
  rfl

/-- Critical E8 routes have the same literal identity-slot form. -/
def criticalRouteE8_identityPresentation
    (o : OrbitProfileFromOrbits.Orbit H)
    (j : Fin ((data H hH).multiplicity o))
    (e : criticalActionPoints .e8 ≃ o.orbit)
    (he : relabelSubgroup e (criticalActionSubgroup .e8) =
      OrbitProfileFromOrbits.orbitImage H o)
    (hp : profile H hH o = .e8 e he) :
    IdentityPresentation
      (S16JointAxisRouting.criticalRouteE8
        H hH o j e he hp).axisSlot.slot := by
  let N := CanonicalOrbitWord.axis
    (S16JointOrbitData.Points H hH)
    (S16JointOrbitData.action H hH) H
    (S16JointOrbitData.data H hH) ⟨o,j⟩
  have hN : N.Normal := CanonicalOrbitWord.axis_normal
    (S16JointOrbitData.Points H hH)
    (S16JointOrbitData.action H hH) H
    (S16JointOrbitData.data H hH) ⟨o,j⟩
  have hmodel : S16JointOrbitData.localModel H hH o =
      BinaryS16JointOrbitData.certificateLocalModel H (.e8 e he) := by
    unfold S16JointOrbitData.localModel
    exact congrArg
      (fun C => BinaryS16JointOrbitData.certificateLocalModel H C) hp
  let E := BinaryS16JointAxisRouting.localModelActionEquivOfEq hmodel
  let M := N.map E.toMonoidHom
  have hM : M.Normal := Subgroup.Normal.map hN E.toMonoidHom E.surjective
  refine ⟨.inl .e8,M,hM,?_⟩
  unfold S16JointAxisRouting.criticalRouteE8
  change @quotientIdentitySlot (.inl .e8) (N.map E.toMonoidHom) hM =
    @quotientIdentitySlot (.inl .e8) M hM
  rfl

/-- The canonical-axis wrapper preserves the fixed proper degree-eight slot. -/
theorem positiveRouteC8_slot_eq_exceptional
    (o : OrbitProfileFromOrbits.Orbit H)
    (j : Fin ((data H hH).multiplicity o))
    (W : BinaryDegreeEightNormalizerSaturatedDirect.OrbitWitness H)
    (hpoint : Quotient.mk'' W.point = o)
    (R : DegreeEightRoute W.action W.axis)
    (hp : profile H hH o = .carrier8 W hpoint R)
    (e : Exceptional)
    (he : degreeEightProperKind R.tag = some e) :
    (S16JointAxisRouting.positiveRouteC8
      H hH o j W hpoint R hp).axisSlot.slot = exceptionalSlot e := by
  rw [S16JointAxisRouting.positiveRouteC8_axisSlot_slot]
  exact degreeEightRoute_slot_eq_exceptional R e he

/-- The canonical-axis wrapper preserves the fixed proper degree-sixteen
slot. -/
theorem positiveRouteC16_slot_eq_exceptional
    (o : OrbitProfileFromOrbits.Orbit H)
    (j : Fin ((data H hH).multiplicity o))
    (W : BinaryDegree16PhysicalAnalyticClosure.OrbitWitness H)
    (hpoint : Quotient.mk'' W.point = o)
    (R : DegreeSixteenRoute W.action W.axis)
    (hp : profile H hH o = .carrier16 W hpoint R)
    (e : Exceptional)
    (he : degreeSixteenProperKind R.tag = some e) :
    (S16JointAxisRouting.positiveRouteC16
      H hH o j W hpoint R hp).axisSlot.slot = exceptionalSlot e := by
  rw [S16JointAxisRouting.positiveRouteC16_axisSlot_slot]
  exact degreeSixteenRoute_slot_eq_exceptional R e he

/-! ## Certificate-level and canonical-word access -/

/-- A certificate with a proper-carrier discriminator routes to the
corresponding literal exceptional slot. -/
theorem routeCertificate_slot_eq_exceptional
    {n : ℕ}
    (H : Subgroup (Equiv.Perm (Fin n)))
    (hH : S16CanonicalCarrierProfile.ResidualSector H)
    (q : Σ o, Fin ((data H hH).multiplicity o))
    (cert : OrbitCertificate H q.1)
    (hp : profile H hH q.1 = cert)
    (e : Exceptional)
    (he : certificateProperKind cert = some e) :
    (S16JointAxisRouting.routeCertificate
      H hH q cert hp).axisSlot.slot = exceptionalSlot e := by
  cases cert with
  | c2 point image =>
      simp [certificateProperKind] at he
  | v4 point image =>
      simp [certificateProperKind] at he
  | d8 point image =>
      simp [certificateProperKind] at he
  | e8 point image =>
      simp [certificateProperKind] at he
  | cyclicFour W hpoint R =>
      simp [certificateProperKind] at he
  | carrier8 W hpoint R =>
      unfold S16JointAxisRouting.routeCertificate
      exact positiveRouteC8_slot_eq_exceptional
        H hH q.1 q.2 W hpoint R hp e he
  | carrier16 W hpoint R =>
      unfold S16JointAxisRouting.routeCertificate
      exact positiveRouteC16_slot_eq_exceptional
        H hH q.1 q.2 W hpoint R hp e he

/-- A certificate without a proper-carrier discriminator routes to a literal
quotient-identity slot.  This is stronger than merely recording the absence
of a proper tag: it exposes the source kind, the retained normal axis, and the
dependent quotient presentation consumed by reverse identity naturality. -/
def routeCertificate_identityPresentation
    {n : ℕ}
    (H : Subgroup (Equiv.Perm (Fin n)))
    (hH : S16CanonicalCarrierProfile.ResidualSector H)
    (q : Σ o, Fin ((data H hH).multiplicity o))
    (cert : OrbitCertificate H q.1)
    (hp : profile H hH q.1 = cert)
    (he : certificateProperKind cert = none) :
    IdentityPresentation
      (S16JointAxisRouting.routeCertificate
        H hH q cert hp).axisSlot.slot := by
  cases cert with
  | c2 e image =>
      exact criticalRouteC2_identityPresentation H hH q.1 q.2 e image hp
  | v4 e image =>
      exact criticalRouteV4_identityPresentation H hH q.1 q.2 e image hp
  | d8 e image =>
      exact criticalRouteD8_identityPresentation H hH q.1 q.2 e image hp
  | e8 e image =>
      exact criticalRouteE8_identityPresentation H hH q.1 q.2 e image hp
  | cyclicFour W hpoint R =>
      exact IdentityPresentation.cast
        (S16JointAxisRouting.positiveRouteC4_axisSlot_slot
          H hH q.1 q.2 W hpoint R hp).symm
        (degreeFourRoute_identityPresentation R)
  | carrier8 W hpoint R =>
      exact IdentityPresentation.cast
        (S16JointAxisRouting.positiveRouteC8_axisSlot_slot
          H hH q.1 q.2 W hpoint R hp).symm
        (degreeEightRoute_identityPresentation R he)
  | carrier16 W hpoint R =>
      exact IdentityPresentation.cast
        (S16JointAxisRouting.positiveRouteC16_axisSlot_slot
          H hH q.1 q.2 W hpoint R hp).symm
        (degreeSixteenRoute_identityPresentation R he)

/-- The optional proper-carrier kind attached to one literal source orbit.
`none` includes every quotient-identity route; `some e` is one of the four
fixed proper carriers. -/
def properKindAt
    {N : ℕ}
    (H : Subgroup (Equiv.Perm (Fin (2 * N))))
    (hH : S16CanonicalCarrierProfile.ResidualSector H)
    (o : OrbitProfileFromOrbits.Orbit H) : Option Exceptional :=
  (S16CanonicalMixedBlockTable.recordAt H hH o).bind properKind

/-- Reading the proper kind from the mixed record agrees with reading it
from the unique certificate which supplied that record. -/
theorem properKindAt_eq_certificateProperKind
    {N : ℕ}
    (H : Subgroup (Equiv.Perm (Fin (2 * N))))
    (hH : S16CanonicalCarrierProfile.ResidualSector H)
    (o : OrbitProfileFromOrbits.Orbit H) :
    properKindAt H hH o =
      certificateProperKind (profile H hH o) := by
  generalize hp : profile H hH o = cert
  cases cert <;>
    simp [properKindAt,S16CanonicalMixedBlockTable.recordAt,
      BinaryS16CanonicalMixedBlockTable.recordOfCertificate,hp,properKind,
      certificateProperKind]

/-- The complete canonical word has only two route shapes at each occurrence:
one of the four literal proper carriers, or a route whose proper discriminator
is absent.  The latter is exactly the quotient-identity side to which
`BinaryCarrierIdentitySlotNaturality` applies. -/
theorem axisRouting_proper_or_noProper
    {N : ℕ}
    (H : Subgroup (Equiv.Perm (Fin (2 * N))))
    (hH : S16CanonicalCarrierProfile.ResidualSector H)
    (q : Σ o, Fin ((data H hH).multiplicity o)) :
    (∃ e : Exceptional,
      properKindAt H hH q.1 = some e ∧
      (S16JointAxisRouting.axisRouting H hH q).axisSlot.slot =
        exceptionalSlot e) ∨
    properKindAt H hH q.1 = none := by
  rw [properKindAt_eq_certificateProperKind]
  generalize hp : profile H hH q.1 = cert
  cases hkind : certificateProperKind cert with
  | none => exact Or.inr rfl
  | some e =>
      left
      refine ⟨e,rfl,?_⟩
      unfold S16JointAxisRouting.axisRouting
      simpa only [hp] using!
        routeCertificate_slot_eq_exceptional H hH q cert hp e hkind

/-- Every canonical occurrence has exactly the route shape needed by the
cross-variable decoder: one of the four fixed exceptional carriers, or an
explicit quotient-identity presentation retaining its normal axis. -/
theorem axisRouting_proper_or_identity
    {N : ℕ}
    (H : Subgroup (Equiv.Perm (Fin (2 * N))))
    (hH : S16CanonicalCarrierProfile.ResidualSector H)
    (q : Σ o, Fin ((data H hH).multiplicity o)) :
    ( ∃ e : Exceptional,
      properKindAt H hH q.1 = some e ∧
      (S16JointAxisRouting.axisRouting H hH q).axisSlot.slot =
        exceptionalSlot e) ∨
    Nonempty (IdentityPresentation
      (S16JointAxisRouting.axisRouting H hH q).axisSlot.slot) := by
  rw [properKindAt_eq_certificateProperKind]
  generalize hp : profile H hH q.1 = cert
  cases hkind : certificateProperKind cert with
  | some e =>
      left
      refine ⟨e,rfl,?_⟩
      unfold S16JointAxisRouting.axisRouting
      simpa only [hp] using!
        routeCertificate_slot_eq_exceptional H hH q cert hp e hkind
  | none =>
      right
      refine ⟨?_⟩
      unfold S16JointAxisRouting.axisRouting
      simpa only [hp] using!
        routeCertificate_identityPresentation H hH q cert hp hkind

/-- Direct accessor for the identity half of the route dichotomy. -/
def axisRouting_identityPresentation_of_properKindAt_eq_none
    {N : ℕ}
    (H : Subgroup (Equiv.Perm (Fin (2 * N))))
    (hH : S16CanonicalCarrierProfile.ResidualSector H)
    (q : Σ o, Fin ((data H hH).multiplicity o))
    (hkind : properKindAt H hH q.1 = none) :
    IdentityPresentation
      (S16JointAxisRouting.axisRouting H hH q).axisSlot.slot := by
  rw [properKindAt_eq_certificateProperKind] at hkind
  unfold S16JointAxisRouting.axisRouting
  exact routeCertificate_identityPresentation H hH q
    (profile H hH q.1) rfl hkind

end SymmetricSubgroupAsymptotics.OrderMoments.S16RouteSlotSkeleton

end
