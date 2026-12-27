module

public import SymmetricSubgroupAsymptotics.OrderMoments.BinaryWideOrderSum
public import SymmetricSubgroupAsymptotics.Binary.BinaryOriginalNoncriticalPhysical

@[expose] public section

/-!
# The order moments of the noncritical binary orbit sectors

The weighted forms of the binary orbit sectors of degree at least `32`: the finite prefix
degrees `1024` and `2048` (`BinaryOriginalFinitePrefixPhysical`), the small pair degrees `32`
through `512` (`BinaryOriginalSmallPairPhysical`), and their unions with the wide sector
(`BinaryOriginalLargePhysical`, `BinaryOriginalNoncriticalPhysical`). The covers and local
envelopes are the unweighted ones. Each row decays exponentially.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-- The sum of two exponentially decaying sequences decays exponentially. -/
theorem exponentialDecay_add {x y : ℕ → ℝ}
    (hx : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop, x n ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)))
    (hy : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop, y n ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ))) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      x n + y n ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) := by
  obtain ⟨C₁, κ₁, hC₁, hκ₁, h₁⟩ := hx
  obtain ⟨C₂, κ₂, hC₂, hκ₂, h₂⟩ := hy
  refine ⟨C₁ + C₂, min κ₁ κ₂, add_pos hC₁ hC₂, lt_min hκ₁ hκ₂, ?_⟩
  filter_upwards [h₁, h₂] with n hn₁ hn₂
  have hfirst : (2 : ℝ) ^ (-κ₁ * (n : ℝ)) ≤ (2 : ℝ) ^ (-min κ₁ κ₂ * (n : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg n)
  have hsecond : (2 : ℝ) ^ (-κ₂ * (n : ℝ)) ≤ (2 : ℝ) ^ (-min κ₁ κ₂ * (n : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg n)
  calc
    _ ≤ C₁ * (2 : ℝ) ^ (-κ₁ * (n : ℝ)) + C₂ * (2 : ℝ) ^ (-κ₂ * (n : ℝ)) := add_le_add hn₁ hn₂
    _ ≤ C₁ * (2 : ℝ) ^ (-min κ₁ κ₂ * (n : ℝ)) + C₂ * (2 : ℝ) ^ (-min κ₁ κ₂ * (n : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hfirst hC₁.le)
        (mul_le_mul_of_nonneg_left hsecond hC₂.le)
    _ = _ := by ring

/-- A decay at rate `1/16` in the form used by the unions. -/
theorem exponentialDecay_of_sixteenth {x : ℕ → ℝ}
    (hx : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, x n ≤ C * (2 : ℝ) ^ (-(n : ℝ) / 16)) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop, x n ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) := by
  obtain ⟨C, hC, h⟩ := hx
  refine ⟨C, 1 / 16, hC, by norm_num, ?_⟩
  filter_upwards [h] with n hn
  have he : -(1 / 16 : ℝ) * (n : ℝ) = -(n : ℝ) / 16 := by ring
  rwa [he]

/-- A family covered by two families has order sum at most the sum of theirs. -/
theorem familyOrderSum_le_add {G : Type*} [Group G] [Finite G] (s : ℕ)
    {F A B : Set (Subgroup G)} (hcover : ∀ H ∈ F, H ∈ A ∨ H ∈ B) :
    familyOrderSum s F ≤ familyOrderSum s A + familyOrderSum s B := by
  let T : Bool → Set (Subgroup G) := fun b => if b then B else A
  have hc := familyOrderSum_union_le s F T (by
    intro H hH
    rcases hcover H hH with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩)
  simpa [T, add_comm] using hc

namespace BinaryOriginalFinitePrefixPhysical

open SymmetricSubgroupAsymptotics.BinaryOriginalFinitePrefixPhysical

local instance prefixOriginalNormal (i : Action)
    (N : {N : Subgroup (action i) // N.Normal}) : N.1.Normal := N.2

theorem orderMoment_le (i : Action) (N : {N : Subgroup (action i) // N.Normal}) (b s : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * momentWeight i N J) ≤
      orderMoment s (b + prefixDegree i N) := by
  simpa only [momentWeight, prefixDegree, Nat.card_fin, pow_one, one_mul] using
    BinaryPairFrame.zeroCutMomentWeight_orderMoment_le (pairing i).chosenFrame N.1 s b 1

/-- The weighted form of `BinaryOriginalFinitePrefixPhysical.directRow`. -/
def directRow (s n m : ℕ) : ℝ :=
  weightedPhysicalDirectRow BinaryOriginalFinitePrefixPhysical.halfDegree action s prefixDegree liftConstant gapParameter n m

theorem directRow_nonneg (s n m : ℕ) : 0 ≤ directRow s n m :=
  weightedPhysicalDirectRow_nonneg BinaryOriginalFinitePrefixPhysical.halfDegree action s prefixDegree liftConstant gapParameter
    liftConstant_nonneg n m

theorem directRow_forward (s : ℕ) {n m : ℕ} (hnm : n ≤ m) : directRow s n m = 0 :=
  weightedPhysicalDirectRow_forward BinaryOriginalFinitePrefixPhysical.halfDegree action s prefixDegree liftConstant gapParameter
    prefix_lt hnm

/-- The weighted form of `BinaryOriginalFinitePrefixPhysical.direct_recurrence`. -/
theorem direct_orderRecurrence (s n : ℕ) (hn : 2048 ≤ n) :
    familyOrderSum s (physicalFamily n) / weightedBenchmark s n ≤
      ∑ m ∈ Finset.range n, directRow s n m * orderMomentRatio s m :=
  fusionPhysicalUnion_direct_orderRecurrence BinaryOriginalFinitePrefixPhysical.halfDegree action s n
    (fun i => (width_le i.1).trans hn) (physicalFamily n) (fun _ _ => True)
    (fun _ _ _ _ => trivial) (cover hn)
    prefixDegree liftConstant gapParameter (fun i N J => momentWeight i N J)
    prefix_lt liftConstant_nonneg
    (fun i N J => original_envelope i N (fun _ => True) J)
    (fun i N => orderMoment_le i N (n - 2 * BinaryOriginalFinitePrefixPhysical.halfDegree i) s)

theorem directRow_decay (s : ℕ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      (∑ m ∈ Finset.range n, directRow s n m) ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  weightedPhysicalDirectRow_decay BinaryOriginalFinitePrefixPhysical.halfDegree action s prefixDegree markerHalf
    liftConstant gapParameter prefix_lt prefix_eq_two_mul liftConstant_nonneg gapParameter_pos

end BinaryOriginalFinitePrefixPhysical

namespace BinaryOriginalSmallPairPhysical

open SymmetricSubgroupAsymptotics.BinaryOriginalSmallPairPhysical

local instance smallPairOriginalNormal (i : Action)
    (N : {N : Subgroup (action i) // N.Normal}) : N.1.Normal := N.2

theorem orderMoment_le (i : Action) (N : {N : Subgroup (action i) // N.Normal}) (b s : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * momentWeight i N J) ≤
      orderMoment s (b + prefixDegree i N) := by
  unfold momentWeight prefixDegree selectedEntry
  split_ifs with hs
  · dsimp only [smallEntry]
    have key : ∀ C : {C : Submodule (ZMod 2) (sectionModule i N) //
        C ≤ (sectionModule i N).ρ.invariants},
        (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s *
          SymmetricSubgroupAsymptotics.OriginalCentralCutFusion.momentWeight
            (sectionModule i N) C J) ≤
        orderMoment s (b + SymmetricSubgroupAsymptotics.OriginalCentralCutFusion.prefixDegree
          (sectionModule i N) C (BinaryOriginalSmallPairPhysical.halfDegree i)) := by
      intro C
      simpa only [pow_one, one_mul] using OriginalCentralCutFusion.momentWeight_orderMoment_le
        (sectionModule i N) C (pairing i).chosenFrame.top.range.subtype Subtype.val_injective
        ((pairing i).chosenFrame.sectionTopQuotient N.1)
        ((pairing i).chosenFrame.sectionTopQuotient_surjective N.1) s b 1
    exact key _
  · dsimp only [largeEntry]
    have key : ∀ C : SymmetricSubgroupAsymptotics.BinaryOrderSevenCharacterCertificate
        (action i) N.1,
        (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * C.momentWeight J) ≤
        orderMoment s (b + C.prefixDegree) := by
      intro C
      simpa only [pow_one, one_mul] using BinaryOrderSevenCharacterCertificate.orderMoment_le C s b 1
    exact key _

/-- The weighted form of `BinaryOriginalSmallPairPhysical.directRow`. -/
def directRow (s n m : ℕ) : ℝ :=
  weightedPhysicalDirectRow BinaryOriginalSmallPairPhysical.halfDegree action s prefixDegree liftConstant gapParameter n m

theorem directRow_nonneg (s n m : ℕ) : 0 ≤ directRow s n m :=
  weightedPhysicalDirectRow_nonneg BinaryOriginalSmallPairPhysical.halfDegree action s prefixDegree liftConstant gapParameter
    liftConstant_nonneg n m

theorem directRow_forward (s : ℕ) {n m : ℕ} (hnm : n ≤ m) : directRow s n m = 0 :=
  weightedPhysicalDirectRow_forward BinaryOriginalSmallPairPhysical.halfDegree action s prefixDegree liftConstant gapParameter
    prefix_lt hnm

/-- The weighted form of `BinaryOriginalSmallPairPhysical.direct_recurrence`. -/
theorem direct_orderRecurrence (s n : ℕ) (hn : 512 ≤ n) :
    familyOrderSum s (physicalFamily n) / weightedBenchmark s n ≤
      ∑ m ∈ Finset.range n, directRow s n m * orderMomentRatio s m :=
  fusionPhysicalUnion_direct_orderRecurrence BinaryOriginalSmallPairPhysical.halfDegree action s n
    (fun i => (width_le i.1).trans hn) (physicalFamily n) (fun _ _ => True)
    (fun _ _ _ _ => trivial) (cover hn)
    prefixDegree liftConstant gapParameter (fun i N J => momentWeight i N J)
    prefix_lt liftConstant_nonneg
    (fun i N J => original_envelope i N (fun _ => True) J)
    (fun i N => orderMoment_le i N (n - 2 * BinaryOriginalSmallPairPhysical.halfDegree i) s)

theorem directRow_decay (s : ℕ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      (∑ m ∈ Finset.range n, directRow s n m) ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  weightedPhysicalDirectRow_decay BinaryOriginalSmallPairPhysical.halfDegree action s prefixDegree markerHalf
    liftConstant gapParameter prefix_lt prefix_eq_two_mul liftConstant_nonneg gapParameter_pos

end BinaryOriginalSmallPairPhysical

namespace BinaryOriginalLargePhysical

open SymmetricSubgroupAsymptotics.BinaryOriginalLargePhysical

/-- The weighted form of `BinaryOriginalLargePhysical.directRow`. -/
def directRow (s n m : ℕ) : ℝ :=
  BinaryOriginalFinitePrefixPhysical.directRow s n m + weightedBinaryWideRow s n m

theorem directRow_nonneg (s n m : ℕ) : 0 ≤ directRow s n m :=
  add_nonneg (BinaryOriginalFinitePrefixPhysical.directRow_nonneg s n m)
    (weightedBinaryWideRow_nonneg s n m)

theorem directRow_forward (s : ℕ) {n m : ℕ} (hnm : n ≤ m) : directRow s n m = 0 := by
  rw [directRow, BinaryOriginalFinitePrefixPhysical.directRow_forward s hnm,
    weightedBinaryWideRow_forward s hnm, add_zero]

/-- The weighted form of `BinaryOriginalLargePhysical.direct_recurrence`. -/
theorem direct_orderRecurrence (s n : ℕ) (hn : 2048 ≤ n) :
    familyOrderSum s (physicalFamily n) / weightedBenchmark s n ≤
      ∑ m ∈ Finset.range n, directRow s n m * orderMomentRatio s m := by
  have hc := familyOrderSum_le_add s (F := physicalFamily n) (cover)
  have hb := div_le_div_of_nonneg_right hc (weightedBenchmark_pos s n).le
  rw [add_div] at hb
  have hs := add_le_add (BinaryOriginalFinitePrefixPhysical.direct_orderRecurrence s n hn)
    (BinaryOriginalWidePhysical.direct_orderRecurrence s n)
  simpa only [directRow, add_mul, Finset.sum_add_distrib] using hb.trans hs

theorem directRow_decay (s : ℕ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      (∑ m ∈ Finset.range n, directRow s n m) ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) := by
  have h := exponentialDecay_add (BinaryOriginalFinitePrefixPhysical.directRow_decay s)
    (exponentialDecay_of_sixteenth (weightedBinaryWideRow_decay s))
  simpa only [directRow, Finset.sum_add_distrib] using h

end BinaryOriginalLargePhysical

namespace BinaryOriginalNoncriticalPhysical

open SymmetricSubgroupAsymptotics.BinaryOriginalNoncriticalPhysical

/-- The weighted form of `BinaryOriginalNoncriticalPhysical.directRow`. -/
def directRow (s n m : ℕ) : ℝ :=
  BinaryOriginalSmallPairPhysical.directRow s n m + BinaryOriginalLargePhysical.directRow s n m

theorem directRow_nonneg (s n m : ℕ) : 0 ≤ directRow s n m :=
  add_nonneg (BinaryOriginalSmallPairPhysical.directRow_nonneg s n m)
    (BinaryOriginalLargePhysical.directRow_nonneg s n m)

theorem directRow_forward (s : ℕ) {n m : ℕ} (hnm : n ≤ m) : directRow s n m = 0 := by
  rw [directRow, BinaryOriginalSmallPairPhysical.directRow_forward s hnm,
    BinaryOriginalLargePhysical.directRow_forward s hnm, add_zero]

/-- The weighted form of `BinaryOriginalNoncriticalPhysical.direct_recurrence`. -/
theorem direct_orderRecurrence (s n : ℕ) (hn : 2048 ≤ n) :
    familyOrderSum s (physicalFamily n) / weightedBenchmark s n ≤
      ∑ m ∈ Finset.range n, directRow s n m * orderMomentRatio s m := by
  have hc := familyOrderSum_le_add s (F := physicalFamily n) (cover)
  have hb := div_le_div_of_nonneg_right hc (weightedBenchmark_pos s n).le
  rw [add_div] at hb
  have hs := add_le_add
    (BinaryOriginalSmallPairPhysical.direct_orderRecurrence s n (by omega))
    (BinaryOriginalLargePhysical.direct_orderRecurrence s n hn)
  simpa only [directRow, add_mul, Finset.sum_add_distrib] using hb.trans hs

theorem directRow_decay (s : ℕ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      (∑ m ∈ Finset.range n, directRow s n m) ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) := by
  have h := exponentialDecay_add (BinaryOriginalSmallPairPhysical.directRow_decay s)
    (BinaryOriginalLargePhysical.directRow_decay s)
  simpa only [directRow, Finset.sum_add_distrib] using h

end BinaryOriginalNoncriticalPhysical

end SymmetricSubgroupAsymptotics.OrderMoments

end
