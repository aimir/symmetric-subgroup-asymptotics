module

public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16RouteActionNaturality
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16ExceptionalDisplayedAction

@[expose] public section

/-!
# Faithful displayed actions of the fixed exceptional S16 slots

This is the carrier-sector copy of `BinaryS16ExceptionalDisplayedAction`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16ExceptionalDisplayedAction`.

Each of the four proper carrier slots retains its original source as a
literal permutation subgroup on eight or sixteen points.  This file moves
that faithful action to the displayed carrier cells.  The construction is
invariant under equality of bundled slots, which is the form needed by the
final cross-key source reflection.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16ExceptionalDisplayedAction

open SymmetricSubgroupAsymptotics.BinaryS16ExceptionalDisplayedAction hiding axisRouting_proper_action routeCertificate_proper_action
export SymmetricSubgroupAsymptotics.BinaryS16ExceptionalDisplayedAction (ExceptionalPoints degreeEightRoute_proper_action degreeSixteenRoute_proper_action exceptionalDisplayedAction exceptionalDisplayedAction_injective exceptionalPointEquiv exceptionalPointEquiv_transportedDisplayedAction exceptionalSourcePerm exceptionalSourcePerm_injective transportedDisplayedAction transportedDisplayedAction_injective transportedDisplayedAction_natural)

open SymmetricSubgroupAsymptotics
open BinaryCarrierMenuSlots
open BinaryCarrierProfileTransport
open BinaryCarrierSlotCastNaturality
open BinaryCarrierWordClosure
open SymmetricSubgroupAsymptotics.BinaryS16RouteActionNaturality hiding axisRouting_identity_action criticalRouteC2_sourceEquiv criticalRouteD8_sourceEquiv criticalRouteE8_sourceEquiv criticalRouteV4_sourceEquiv positiveRouteC16_sourceEquiv positiveRouteC16_sourceEquiv_direct positiveRouteC4_sourceEquiv positiveRouteC4_sourceEquiv_direct positiveRouteC8_sourceEquiv positiveRouteC8_sourceEquiv_direct routeCertificate_identity_action
open S16RouteActionNaturality
open SymmetricSubgroupAsymptotics.BinaryS16RouteSlotSkeleton hiding axisRouting_identityPresentation_of_properKindAt_eq_none axisRouting_proper_or_identity axisRouting_proper_or_noProper criticalRouteC2_identityPresentation criticalRouteD8_identityPresentation criticalRouteE8_identityPresentation criticalRouteV4_identityPresentation positiveRouteC16_slot_eq_exceptional positiveRouteC8_slot_eq_exceptional properKindAt properKindAt_eq_certificateProperKind routeCertificate_identityPresentation routeCertificate_slot_eq_exceptional
open S16RouteSlotSkeleton
/-- Certificate-level proper-route naturality.  The route source equivalence,
the fixed exceptional displayed action, and the certificate point chart form
one commuting faithful action square. -/
theorem routeCertificate_proper_action
    {N : ℕ} (H : Subgroup (Equiv.Perm (Fin (2 * N))))
    (hH : S16CanonicalCarrierProfile.ResidualSector H)
    (q : Σ o, Fin ((S16JointOrbitData.data H hH).multiplicity o))
    (cert : BinaryS16DirectCertifiedOrbitProfile.OrbitCertificate H q.1)
    (hp : S16DirectCertifiedOrbitProfile.profile H hH q.1 = cert)
    (e : Exceptional)
    (he : certificateProperKind cert = some e)
    (hslot :
      (S16JointAxisRouting.routeCertificate
        H hH q cert hp).axisSlot.slot = exceptionalSlot e) :
    ∀ (u : S16JointOrbitData.action H hH q.1)
      (z : Σ c : (S16JointAxisRouting.routeCertificate
          H hH q cert hp).axisSlot.slot.Cells,
        mixturePoints
          ((S16JointAxisRouting.routeCertificate
            H hH q cert hp).axisSlot.slot.color c)),
      S16FusionNaturalPointChart.certificateSlotChartExact
          H hH q cert hp
          (transportedDisplayedAction e hslot
            ((S16JointAxisRouting.routeCertificate
              H hH q cert hp).axisSlot.sourceEquiv u) z) =
        ((BinaryS16JointAxisRouting.localModelActionEquivOfEq
          (congrArg
            (BinaryS16JointOrbitData.certificateLocalModel H) hp) u :
          (BinaryS16JointOrbitData.certificateLocalModel H cert).action) :
            Equiv.Perm _)
          (S16FusionNaturalPointChart.certificateSlotChartExact
            H hH q cert hp z) := by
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
      intro u z
      simp only [S16JointAxisRouting.routeCertificate] at hslot ⊢
      rw [positiveRouteC8_sourceEquiv_direct H hH q W hpoint R hp]
      let v : W.action :=
        BinaryS16JointAxisRouting.localModelActionEquivOfEq
          (congrArg (BinaryS16JointOrbitData.certificateLocalModel H) hp) u
      change R.displayedPointEquiv
          (transportedDisplayedAction e hslot
            (R.certified.axisSlot.sourceEquiv v) z) =
        ((v : Equiv.Perm (Fin 8)) (R.displayedPointEquiv z))
      exact degreeEightRoute_proper_action R e he hslot v z
  | carrier16 W hpoint R =>
      intro u z
      simp only [S16JointAxisRouting.routeCertificate] at hslot ⊢
      rw [positiveRouteC16_sourceEquiv_direct H hH q W hpoint R hp]
      let v : W.action :=
        BinaryS16JointAxisRouting.localModelActionEquivOfEq
          (congrArg (BinaryS16JointOrbitData.certificateLocalModel H) hp) u
      change R.displayedPointEquiv
          (transportedDisplayedAction e hslot
            (R.certified.axisSlot.sourceEquiv v) z) =
        ((v : Equiv.Perm (Fin 16)) (R.displayedPointEquiv z))
      exact degreeSixteenRoute_proper_action R e he hslot v z

/-- Proper-route naturality for the selected canonical occurrence. -/
theorem axisRouting_proper_action
    {N : ℕ} (H : Subgroup (Equiv.Perm (Fin (2 * N))))
    (hH : S16CanonicalCarrierProfile.ResidualSector H)
    (q : Σ o, Fin ((S16JointOrbitData.data H hH).multiplicity o))
    (e : Exceptional)
    (he : properKindAt H hH q.1 = some e)
    (hslot : (S16JointAxisRouting.axisRouting
      H hH q).axisSlot.slot = exceptionalSlot e) :
    ∀ (u : S16JointOrbitData.action H hH q.1)
      (z : Σ c : (S16JointAxisRouting.axisRouting
          H hH q).axisSlot.slot.Cells,
        mixturePoints
          ((S16JointAxisRouting.axisRouting
            H hH q).axisSlot.slot.color c)),
      S16FusionNaturalPointChart.slotChart H hH q
          (transportedDisplayedAction e hslot
            ((S16JointAxisRouting.axisRouting
              H hH q).axisSlot.sourceEquiv u) z) =
        (u : Equiv.Perm _) (S16FusionNaturalPointChart.slotChart H hH q z) := by
  have he' : certificateProperKind
      (S16DirectCertifiedOrbitProfile.profile H hH q.1) = some e := by
    simpa only [properKindAt_eq_certificateProperKind] using! he
  simpa only [S16JointAxisRouting.axisRouting,
    S16FusionNaturalPointChart.certificateSlotChartExact_selected,
    S16JointOrbitData.localModel,
    S16JointOrbitData.action] using!
      routeCertificate_proper_action H hH q
        (S16DirectCertifiedOrbitProfile.profile H hH q.1)
        rfl e he' hslot

end SymmetricSubgroupAsymptotics.OrderMoments.S16ExceptionalDisplayedAction

end
