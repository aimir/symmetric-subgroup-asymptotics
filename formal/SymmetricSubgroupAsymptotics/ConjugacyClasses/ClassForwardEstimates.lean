module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassMoments

@[expose] public section

/-!
# Class forward estimates

The class form of `OrderForwardEstimate`: an error in degree `n` is at most an exponentially small
scalar plus a forward row of exponentially small mass against the class moment ratios. Bounds
combine by `of_le` and `add`. A sector bounded eventually by a scalar and a row whose masses decay
exponentially has a forward estimate (`ofDecay`, `ofRow`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators

namespace SymmetricSubgroupAsymptotics

/-- An exponential forward estimate against the class moment ratios. -/
structure ClassForwardEstimate (s : ℕ) (error : ℕ → ℝ) where
  scalar : ℕ → ℝ
  kernel : ℕ → ℕ → ℝ
  threshold : ℕ
  rate : ℝ
  scalarConst : ℝ
  rowConst : ℝ
  rate_pos : 0 < rate
  scalarConst_pos : 0 < scalarConst
  rowConst_nonneg : 0 ≤ rowConst
  kernel_nonneg :
    ∀ n, threshold ≤ n → ∀ m ∈ Finset.range n, 0 ≤ kernel n m
  recurrence :
    ∀ n, threshold ≤ n →
      error n ≤ scalar n + ∑ m ∈ Finset.range n, kernel n m * classMomentRatio s m
  scalar_decay :
    ∀ n, threshold ≤ n → scalar n ≤ scalarConst * (2 : ℝ) ^ (-rate * (n : ℝ))
  row_decay :
    ∀ n, threshold ≤ n →
      (∑ m ∈ Finset.range n, kernel n m) ≤ rowConst * (2 : ℝ) ^ (-rate * (n : ℝ))

namespace ClassForwardEstimate

variable {s : ℕ}

/-- A forward estimate for a majorant applies to any eventually smaller error. -/
def of_le {error majorant : ℕ → ℝ}
    (E : ClassForwardEstimate s majorant) (N : ℕ)
    (h : ∀ n, N ≤ n → error n ≤ majorant n) :
    ClassForwardEstimate s error where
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

/-- Two sectors add to one forward estimate. -/
def add {error₁ error₂ : ℕ → ℝ}
    (E₁ : ClassForwardEstimate s error₁) (E₂ : ClassForwardEstimate s error₂) :
    ClassForwardEstimate s (fun n => error₁ n + error₂ n) where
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
          (E₁.scalar n + ∑ m ∈ Finset.range n, E₁.kernel n m * classMomentRatio s m) +
          (E₂.scalar n + ∑ m ∈ Finset.range n, E₂.kernel n m * classMomentRatio s m) :=
        add_le_add h₁ h₂
      _ = E₁.scalar n + E₂.scalar n +
          ∑ m ∈ Finset.range n, (E₁.kernel n m + E₂.kernel n m) * classMomentRatio s m := by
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

/-- Two eventual exponential bounds hold together, with one constant and one rate. -/
theorem exists_common_decay {f g : ℕ → ℝ}
    (hf : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop, f n ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)))
    (hg : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop, g n ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ))) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      f n ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) ∧ g n ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) := by
  obtain ⟨C₁, κ₁, hC₁, hκ₁, h₁⟩ := hf
  obtain ⟨C₂, κ₂, hC₂, hκ₂, h₂⟩ := hg
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h₁.and h₂)
  refine ⟨C₁ + C₂, min κ₁ κ₂, by positivity, lt_min hκ₁ hκ₂, N, fun n hn => ?_⟩
  obtain ⟨hf', hg'⟩ := hN n hn
  have e₁ := mul_le_mul_of_nonneg_left (rpow_le_min_left κ₁ κ₂ n) hC₁.le
  have e₂ := mul_le_mul_of_nonneg_left (rpow_le_min_right κ₁ κ₂ n) hC₂.le
  have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (-min κ₁ κ₂ * (n : ℝ)) := by positivity
  constructor <;> nlinarith

/-- A sector bounded eventually by a scalar and a nonnegative forward row, both of exponentially
small mass. -/
def ofDecay {error : ℕ → ℝ} (scalar : ℕ → ℝ) (kernel : ℕ → ℕ → ℝ) (N₀ : ℕ)
    (hnonneg : ∀ n m, 0 ≤ kernel n m)
    (hrec : ∀ n, N₀ ≤ n →
      error n ≤ scalar n + ∑ m ∈ Finset.range n, kernel n m * classMomentRatio s m)
    (hscalar : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      scalar n ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)))
    (hrow : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ m ∈ Finset.range n, kernel n m ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ))) :
    ClassForwardEstimate s error := by
  have hd := exists_common_decay hscalar hrow
  let C : ℝ := Classical.choose hd
  have hCκ := Classical.choose_spec hd
  let κ : ℝ := Classical.choose hCκ
  have hspec := Classical.choose_spec hCκ
  have hC : 0 < C := hspec.1
  have hκ : 0 < κ := hspec.2.1
  let N : ℕ := Classical.choose hspec.2.2
  have hN := Classical.choose_spec hspec.2.2
  exact
    { scalar := scalar
      kernel := kernel
      threshold := max N₀ N
      rate := κ
      scalarConst := C
      rowConst := C
      rate_pos := hκ
      scalarConst_pos := hC
      rowConst_nonneg := hC.le
      kernel_nonneg := fun n _ m _ => hnonneg n m
      recurrence := fun n hn => hrec n ((le_max_left N₀ N).trans hn)
      scalar_decay := fun n hn => (hN n ((le_max_right N₀ N).trans hn)).1
      row_decay := fun n hn => (hN n ((le_max_right N₀ N).trans hn)).2 }

/-- A sector bounded eventually by one nonnegative forward row of exponentially small mass. -/
def ofRow {error : ℕ → ℝ} (kernel : ℕ → ℕ → ℝ) (N₀ : ℕ)
    (hnonneg : ∀ n m, 0 ≤ kernel n m)
    (hrec : ∀ n, N₀ ≤ n →
      error n ≤ ∑ m ∈ Finset.range n, kernel n m * classMomentRatio s m)
    (hdecay : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ m ∈ Finset.range n, kernel n m ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ))) :
    ClassForwardEstimate s error :=
  ofDecay (fun _ => 0) kernel N₀ hnonneg
    (fun n hn => (hrec n hn).trans_eq (zero_add _).symm)
    ⟨1, 1, one_pos, one_pos, Filter.Eventually.of_forall fun n => by
      show (0 : ℝ) ≤ 1 * (2 : ℝ) ^ (-1 * (n : ℝ))
      positivity⟩ hdecay

end ClassForwardEstimate

end SymmetricSubgroupAsymptotics

end
