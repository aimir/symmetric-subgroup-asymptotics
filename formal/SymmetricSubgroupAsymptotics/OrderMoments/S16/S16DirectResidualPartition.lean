module

public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16JointCertifiedWord
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16ResidualPartition
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16DirectResidualPartition

@[expose] public section

/-!
# Direct unmarked S16 residual partition

This is the carrier-sector copy of `BinaryS16DirectResidualPartition`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16DirectResidualPartition`.

The partition is keyed by the old support of the same Type-valued joint
profile used by the certified word.  No comparison with the earlier checked
profile, and no orbit or route marking, is used.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16DirectResidualPartition

open SymmetricSubgroupAsymptotics.BinaryS16DirectResidualPartition hiding DirectPositiveResidualFamily directPositive_or_isEvenCritical partitionUnderlying partitionUnderlying_residualPartition residualFamily_card_le_partition residualPartition residualPartition_injective

open SymmetricSubgroupAsymptotics
open SymmetricSubgroupAsymptotics.BinaryS16CanonicalCarrierProfile hiding HasPositiveSupport ResidualSector checkedProfile checked_hasPositiveSupport_or_allCritical checked_hasPositiveSupport_or_isEvenCritical exists_realization hasPositiveSupport_or_allCritical hasPositiveSupport_or_isEvenCritical profile profile_realizes
open S16CanonicalCarrierProfile
open SymmetricSubgroupAsymptotics.BinaryS16ResidualPartition hiding PositiveResidualFamily ResidualFamily partitionUnderlying partitionUnderlying_residualPartition residualFamily_card_le_partition residualPartition residualPartition_injective
open S16ResidualPartition
local instance subgroupFinite {G : Type} [Group G] [Finite G] :
    Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G ↦ (H : Set G))
    SetLike.coe_injective

/-- The original residual subgroups whose direct joint-profile old support is
positive. -/
abbrev DirectPositiveResidualFamily (N : ℕ) :=
  {H : ResidualFamily N //
    0 < S16JointOrbitData.oldSupport H.1 H.2}

/-- The direct numerical support dichotomy. -/
theorem directPositive_or_isEvenCritical {N : ℕ}
    (H : Subgroup (Equiv.Perm (Fin (2 * N))))
    (hH : ResidualSector H) :
    0 < S16JointOrbitData.oldSupport H hH ∨
      IsEvenCriticalSubgroup N H := by
  rcases S16JointOrbitData.hasPositiveOrbit_or_isEvenCritical H hH with
    hp | hc
  · exact Or.inl
      ((S16JointOrbitData.hasPositiveOrbit_iff_oldSupport_pos H hH).mp hp)
  · exact Or.inr hc

/-- Forget the branch tag while retaining the literal permutation subgroup. -/
def partitionUnderlying (N : ℕ) :
    DirectPositiveResidualFamily N ⊕ EvenCriticalSubgroups N →
      Subgroup (Equiv.Perm (Fin (2 * N)))
  | .inl H => H.1.1
  | .inr H => H.1

/-- Deterministic direct-support partition into the physical positive branch
or the existing complete even-critical owner. -/
def residualPartition (N : ℕ) :
    ResidualFamily N → DirectPositiveResidualFamily N ⊕ EvenCriticalSubgroups N :=
  fun H =>
    if hpositive : 0 < S16JointOrbitData.oldSupport H.1 H.2 then
      .inl ⟨H,hpositive⟩
    else
      .inr ⟨H.1,(directPositive_or_isEvenCritical H.1 H.2).resolve_left
        hpositive⟩

@[simp] theorem partitionUnderlying_residualPartition (N : ℕ)
    (H : ResidualFamily N) :
    partitionUnderlying N (residualPartition N H) = H.1 := by
  unfold residualPartition
  split <;> rfl

theorem residualPartition_injective (N : ℕ) :
    Function.Injective (residualPartition N) := by
  intro H K h
  apply Subtype.ext
  calc
    H.1 = partitionUnderlying N (residualPartition N H) :=
      (partitionUnderlying_residualPartition N H).symm
    _ = partitionUnderlying N (residualPartition N K) :=
      congrArg (partitionUnderlying N) h
    _ = K.1 := partitionUnderlying_residualPartition N K

/-- Cardinal form of the direct unmarked split. -/
theorem residualFamily_card_le_partition (N : ℕ) :
    Nat.card (ResidualFamily N) ≤
      Nat.card (DirectPositiveResidualFamily N) +
        Nat.card (EvenCriticalSubgroups N) := by
  letI : Finite (EvenCriticalSubgroups N) := by
    rw [← criticalSubgroups_even N]
    infer_instance
  calc
    Nat.card (ResidualFamily N) ≤
        Nat.card (DirectPositiveResidualFamily N ⊕ EvenCriticalSubgroups N) :=
      Nat.card_le_card_of_injective (residualPartition N)
        (residualPartition_injective N)
    _ = Nat.card (DirectPositiveResidualFamily N) +
        Nat.card (EvenCriticalSubgroups N) := Nat.card_sum

end SymmetricSubgroupAsymptotics.OrderMoments.S16DirectResidualPartition

end
