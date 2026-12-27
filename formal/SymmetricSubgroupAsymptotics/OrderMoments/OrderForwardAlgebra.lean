module

public import SymmetricSubgroupAsymptotics.OrderMoments.OrderFrontierClosure

@[expose] public section

/-!
# Algebra of weighted forward estimates

The weighted forms of `ExponentialForwardEstimate.of_le` and `ExponentialForwardEstimate.add`,
and a constructor for a sector bounded by one forward row of exponentially small mass.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators

namespace SymmetricSubgroupAsymptotics.OrderMoments.OrderFrontierClosure

namespace OrderForwardEstimate

variable {s : ℕ}

/-- A forward estimate for a majorant applies to any eventually smaller error. -/
def of_le {error majorant : ℕ → ℝ}
    (E : OrderForwardEstimate s majorant) (N : ℕ)
    (h : ∀ n, N ≤ n → error n ≤ majorant n) :
    OrderForwardEstimate s error where
  scalar := E.scalar
  kernel := E.kernel
  threshold := max N E.threshold
  rate := E.rate
  scalarConst := E.scalarConst
  rowConst := E.rowConst
  rate_pos := E.rate_pos
  scalarConst_pos := E.scalarConst_pos
  rowConst_nonneg := E.rowConst_nonneg
  kernel_nonneg := by
    intro n hn m hm
    exact E.kernel_nonneg n ((le_max_right N E.threshold).trans hn) m hm
  recurrence := by
    intro n hn
    exact (h n ((le_max_left N E.threshold).trans hn)).trans
      (E.recurrence n ((le_max_right N E.threshold).trans hn))
  scalar_decay := by
    intro n hn
    exact E.scalar_decay n ((le_max_right N E.threshold).trans hn)
  row_decay := by
    intro n hn
    exact E.row_decay n ((le_max_right N E.threshold).trans hn)

theorem rpow_le_min_left (a b : ℝ) (n : ℕ) :
    (2 : ℝ) ^ (-a * (n : ℝ)) ≤ (2 : ℝ) ^ (-min a b * (n : ℝ)) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith [Nat.cast_nonneg (α := ℝ) n, min_le_left a b]

theorem rpow_le_min_right (a b : ℝ) (n : ℕ) :
    (2 : ℝ) ^ (-b * (n : ℝ)) ≤ (2 : ℝ) ^ (-min a b * (n : ℝ)) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith [Nat.cast_nonneg (α := ℝ) n, min_le_right a b]

/-- Two sectors add to one forward estimate. The rate is the minimum of the two rates and the
constants add. -/
def add {error₁ error₂ : ℕ → ℝ}
    (E₁ : OrderForwardEstimate s error₁) (E₂ : OrderForwardEstimate s error₂) :
    OrderForwardEstimate s (fun n => error₁ n + error₂ n) where
  scalar := fun n => E₁.scalar n + E₂.scalar n
  kernel := fun n m => E₁.kernel n m + E₂.kernel n m
  threshold := max E₁.threshold E₂.threshold
  rate := min E₁.rate E₂.rate
  scalarConst := E₁.scalarConst + E₂.scalarConst
  rowConst := E₁.rowConst + E₂.rowConst
  rate_pos := lt_min E₁.rate_pos E₂.rate_pos
  scalarConst_pos := add_pos E₁.scalarConst_pos E₂.scalarConst_pos
  rowConst_nonneg := add_nonneg E₁.rowConst_nonneg E₂.rowConst_nonneg
  kernel_nonneg := by
    intro n hn m hm
    exact add_nonneg
      (E₁.kernel_nonneg n ((le_max_left E₁.threshold E₂.threshold).trans hn) m hm)
      (E₂.kernel_nonneg n ((le_max_right E₁.threshold E₂.threshold).trans hn) m hm)
  recurrence := by
    intro n hn
    have h₁ := E₁.recurrence n ((le_max_left E₁.threshold E₂.threshold).trans hn)
    have h₂ := E₂.recurrence n ((le_max_right E₁.threshold E₂.threshold).trans hn)
    calc
      error₁ n + error₂ n ≤
          (E₁.scalar n + ∑ m ∈ Finset.range n, E₁.kernel n m * orderMomentRatio s m) +
          (E₂.scalar n + ∑ m ∈ Finset.range n, E₂.kernel n m * orderMomentRatio s m) :=
        add_le_add h₁ h₂
      _ = E₁.scalar n + E₂.scalar n +
          ∑ m ∈ Finset.range n, (E₁.kernel n m + E₂.kernel n m) * orderMomentRatio s m := by
        simp only [add_mul, Finset.sum_add_distrib]
        ring
  scalar_decay := by
    intro n hn
    have h₁ := E₁.scalar_decay n ((le_max_left E₁.threshold E₂.threshold).trans hn)
    have h₂ := E₂.scalar_decay n ((le_max_right E₁.threshold E₂.threshold).trans hn)
    calc
      E₁.scalar n + E₂.scalar n ≤
          E₁.scalarConst * (2 : ℝ) ^ (-E₁.rate * (n : ℝ)) +
          E₂.scalarConst * (2 : ℝ) ^ (-E₂.rate * (n : ℝ)) := add_le_add h₁ h₂
      _ ≤ E₁.scalarConst * (2 : ℝ) ^ (-min E₁.rate E₂.rate * (n : ℝ)) +
          E₂.scalarConst * (2 : ℝ) ^ (-min E₁.rate E₂.rate * (n : ℝ)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (rpow_le_min_left _ _ n) E₁.scalarConst_pos.le)
          (mul_le_mul_of_nonneg_left (rpow_le_min_right _ _ n) E₂.scalarConst_pos.le)
      _ = (E₁.scalarConst + E₂.scalarConst) *
          (2 : ℝ) ^ (-min E₁.rate E₂.rate * (n : ℝ)) := by ring
  row_decay := by
    intro n hn
    have h₁ := E₁.row_decay n ((le_max_left E₁.threshold E₂.threshold).trans hn)
    have h₂ := E₂.row_decay n ((le_max_right E₁.threshold E₂.threshold).trans hn)
    calc
      (∑ m ∈ Finset.range n, (E₁.kernel n m + E₂.kernel n m)) =
          (∑ m ∈ Finset.range n, E₁.kernel n m) + ∑ m ∈ Finset.range n, E₂.kernel n m := by
        simp only [Finset.sum_add_distrib]
      _ ≤ E₁.rowConst * (2 : ℝ) ^ (-E₁.rate * (n : ℝ)) +
          E₂.rowConst * (2 : ℝ) ^ (-E₂.rate * (n : ℝ)) := add_le_add h₁ h₂
      _ ≤ E₁.rowConst * (2 : ℝ) ^ (-min E₁.rate E₂.rate * (n : ℝ)) +
          E₂.rowConst * (2 : ℝ) ^ (-min E₁.rate E₂.rate * (n : ℝ)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (rpow_le_min_left _ _ n) E₁.rowConst_nonneg)
          (mul_le_mul_of_nonneg_left (rpow_le_min_right _ _ n) E₂.rowConst_nonneg)
      _ = (E₁.rowConst + E₂.rowConst) * (2 : ℝ) ^ (-min E₁.rate E₂.rate * (n : ℝ)) := by ring

/-- A sector bounded by one nonnegative forward row whose total mass decays exponentially. -/
def ofRow {error : ℕ → ℝ} (kernel : ℕ → ℕ → ℝ) (N₀ : ℕ)
    (hnonneg : ∀ n m, 0 ≤ kernel n m)
    (hrec : ∀ n, N₀ ≤ n →
      error n ≤ ∑ m ∈ Finset.range n, kernel n m * orderMomentRatio s m)
    (hdecay : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ m ∈ Finset.range n, kernel n m ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ))) :
    OrderForwardEstimate s error := by
  let C : ℝ := Classical.choose hdecay
  have hCκ := Classical.choose_spec hdecay
  let κ : ℝ := Classical.choose hCκ
  have hspec := Classical.choose_spec hCκ
  have hC : 0 < C := hspec.1
  have hκ : 0 < κ := hspec.2.1
  let V := eventually_atTop.mp hspec.2.2
  let N : ℕ := Classical.choose V
  have hN := Classical.choose_spec V
  refine
    { scalar := fun _ => 0
      kernel := kernel
      threshold := max N₀ N
      rate := κ
      scalarConst := 1
      rowConst := C
      rate_pos := hκ
      scalarConst_pos := by norm_num
      rowConst_nonneg := hC.le
      kernel_nonneg := ?_
      recurrence := ?_
      scalar_decay := ?_
      row_decay := ?_ }
  · intro n _ m _
    exact hnonneg n m
  · intro n hn
    exact (hrec n ((le_max_left N₀ N).trans hn)).trans_eq (zero_add _).symm
  · intro n _
    positivity
  · intro n hn
    exact hN n ((le_max_right N₀ N).trans hn)

end OrderForwardEstimate

end SymmetricSubgroupAsymptotics.OrderMoments.OrderFrontierClosure

end
