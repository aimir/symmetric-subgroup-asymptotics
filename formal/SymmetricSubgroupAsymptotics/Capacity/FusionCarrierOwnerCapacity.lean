module

public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierEpiSurvival
public import SymmetricSubgroupAsymptotics.Capacity.FusionCompleteSourceEnvelope
public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2OwnerCapacityFrontier

@[expose] public section

/-!
# Reversible carriers for the owner-or-capacity envelope

An unowned original normal axis may be bounded after transporting it through
a checked permutation carrier.  The carrier remembers the literal original
source and normal axis, while `carrierInverseSurvival` tests acceptance on the
inverse reconstructed original subgroup.  Consequently the exterior subgroup
`J`, every preceding first-owner exclusion, and the original quotient-map
multiplicity are unchanged.

This file is the interface between intrinsic carrier counts and the reusable
general non-2 owner-or-capacity theorem.  It does not assume that a carrier is
accepted by an earlier owner and it does not replace the intrinsic carrier
envelope by a structural state description.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics

/-- A checked reversible carrier attached to one literal normal axis of the
original permutation action.  The carrier degree may depend on the axis. -/
structure FusionAxisCarrier {w : ℕ}
    (U : Subgroup (Equiv.Perm (Fin w)))
    (N : {N : Subgroup U // N.Normal}) where
  degree : ℕ
  checked : CheckedPermutationCarrier w degree
  source_eq : checked.source = U
  axis_eq : checked.axis = N.1.map U.subtype

namespace FusionAxisCarrier

/-- An intrinsic carrier bound returns to the exact original surviving-epi
count.  In particular, the same complete exterior source `J` occurs on both
sides and survival is checked after inverse reconstruction of the original
subgroup. -/
theorem survivingEpiCount_le_of_intrinsic
    {w b : ℕ}
    {U : Subgroup (Equiv.Perm (Fin w))}
    {P : Subgroup (U × Equiv.Perm (Fin b)) → Prop}
    {N : {N : Subgroup U // N.Normal}}
    (K : FusionAxisCarrier U N)
    (J : Subgroup (Equiv.Perm (Fin b)))
    (Accepted : Subgroup (K.checked.carrier × Equiv.Perm (Fin b)) → Prop)
    (haccept : ∀ δ : GroupEpimorphism J K.checked.quotient,
      K.checked.carrierInverseSurvival K.source_eq P
          (fusionQuotientGraph K.checked.beta J δ.1) →
        Accepted (fusionQuotientGraph K.checked.beta J δ.1))
    (B : ℝ)
    (henvelope :
      (Nat.card {δ : GroupEpimorphism J K.checked.quotient //
        Accepted (fusionQuotientGraph K.checked.beta J δ.1)} : ℝ) ≤ B) :
    fusionSurvivingEpiCount U P N J ≤ B := by
  exact K.checked.originalSurvivingEpiCount_le_of_carrier_envelope
    K.source_eq P N K.axis_eq J Accepted haccept B henvelope

end FusionAxisCarrier

end SymmetricSubgroupAsymptotics

end
