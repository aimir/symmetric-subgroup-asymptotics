module

public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierOriginalLabelTargetAccessors
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16DirectPhysicalTarget
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16TargetOrbitAccessor

@[expose] public section

/-!
# Exact target orbits for the direct S16 word

This is the carrier-sector copy of `BinaryS16TargetOrbitAccessor`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16TargetOrbitAccessor`.

The public direct target is cast in its half-degree and old-support indices.
This file removes those two numerical casts at the semantic boundary and
recovers fullness on the exact fusion-natural chart over the original labels.
The chart itself remains uncounted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16TargetOrbitAccessor

open SymmetricSubgroupAsymptotics.BinaryS16TargetOrbitAccessor hiding rawTarget_full targetSubgroup_full

open SymmetricSubgroupAsymptotics
open BinaryCarrierActualDecoratedTransport
open BinaryCarrierOriginalLabelTargetAccessors
open BinaryCarrierOriginalLabelWordTarget
open BinaryCarrierProfileTransport
open SymmetricSubgroupAsymptotics.BinaryS16DirectPhysicalTarget hiding Actual ambientEmbedding_wordPointChart blocks fixedLiteralPointChart hasNoncritical oldSupport_eq oldSupport_pos parameter_eq rawTarget residualSector retention slot subgroup target wordLiteralPointChart wordLiteralPointChart_eq wordLiteralPointChart_trans_parameterCast wordParameterCast wordPointChart wordSource
open S16DirectPhysicalTarget
variable {N : ℕ} (C : BinaryS16DirectFixedSupportClosure.SupportIndex N)

/-- Before the outer numeric cast, the target is full on the precise supplied
word chart used by the producer. -/
theorem rawTarget_full (H : Actual C) :
    OrbitProfileFullOn mixtureAction (wordPointChart C H)
      (rawTarget C H).2.1 := by
  have hfull := wordPhysicalTargetOn_full
    (slot C H) (wordPointChart C H) (wordSource C H)
  simpa [rawTarget,wordTargetOn] using! hfull

/-- The public target subgroup is full on the exact fusion-natural point
chart on the original `Fin (2*N)` labels. -/
theorem targetSubgroup_full (H : Actual C) :
    OrbitProfileFullOn mixtureAction
      (S16FusionNaturalPointChart.pointChart
        (subgroup C H) (residualSector C H))
      (relabelSubgroup
        (Equiv.cast (congrArg (fun M : ℕ ↦ Fin (2 * M))
          (parameter_eq C H)))
        (rawTarget C H).2.1) := by
  let e := Equiv.cast (congrArg (fun M : ℕ ↦ Fin (2 * M))
    (parameter_eq C H))
  have hfull := (rawTarget_full C H).relabel e
  have hchart : (wordPointChart C H).trans e =
      S16FusionNaturalPointChart.pointChart
        (subgroup C H) (residualSector C H) := by
    dsimp [e]
    unfold wordPointChart
    rw [Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]
  rw [hchart] at hfull
  exact hfull

end SymmetricSubgroupAsymptotics.OrderMoments.S16TargetOrbitAccessor

end
