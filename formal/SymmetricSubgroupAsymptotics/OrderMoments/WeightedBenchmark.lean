module

public import SymmetricSubgroupAsymptotics.Capacity.FusionPointingRatio

@[expose] public section

/-!
# The order-weighted benchmark

For `s : ℕ`, the sum of `|H|^s` over the subgroups `H` of `S_n` is compared with
`B_s(n) = n! G_m(s) (C_m(s) + η 3^s C_{m-1}(s) / 6)`, where `m = ⌊n/2⌋`, `η = n mod 2`,
`G_m(s) = ∑_j [m choose j]_2 2^{sj}`, and `C_j(s)` is the coefficient of `x^j` in
`exp(x/2 + (1/24 + 2^s/8) x² + 2^s x⁴/384)`. At `s = 0` it is the benchmark `L_n`
(`weightedBenchmark_zero`).

This file proves the coefficient and Gaussian bounds that the weighted recurrence
uses: a backward shift of `C_j(s)`, upper and lower Gaussian bounds for `G_m(s)`, their
ratio, and the exact factorial cancellation between an even and an arbitrary degree.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-! ### Coefficients of `exp(α x + β x² + γ x⁴)` -/

/-- The term `α^a/a! · β^b/b! · γ^d/d!`. -/
def quarticTerm (α β γ : ℚ) (a b d : ℕ) : ℚ :=
  α ^ a / a.factorial * (β ^ b / b.factorial) * (γ ^ d / d.factorial)

/-- The term of index `(a, b, d)` in the coefficient of `x^r`. -/
def quarticSummand (α β γ : ℚ) (r a b d : ℕ) : ℚ :=
  if a + 2 * b + 4 * d = r then quarticTerm α β γ a b d else 0

/-- The coefficient of `x^r` in `exp(α x + β x² + γ x⁴)`. -/
def quarticCoefficient (α β γ : ℚ) (r : ℕ) : ℚ :=
  ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1), ∑ d ∈ Finset.range (r + 1),
    quarticSummand α β γ r a b d

variable {α β γ : ℚ}

theorem quarticTerm_nonneg (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (a b d : ℕ) :
    0 ≤ quarticTerm α β γ a b d := by
  unfold quarticTerm
  positivity

theorem quarticSummand_nonneg (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (r a b d : ℕ) :
    0 ≤ quarticSummand α β γ r a b d := by
  unfold quarticSummand
  split_ifs
  · exact quarticTerm_nonneg hα hβ hγ a b d
  · exact le_rfl

theorem quarticTerm_succ (a b d : ℕ) :
    quarticTerm α β γ (a + 1) b d * ((a + 1 : ℕ) : ℚ) = α * quarticTerm α β γ a b d := by
  unfold quarticTerm
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  have ha : (a.factorial : ℚ) ≠ 0 := by positivity
  have ha1 : ((a : ℚ) + 1) ≠ 0 := by positivity
  field_simp

theorem quarticCoefficient_nonneg (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (r : ℕ) :
    0 ≤ quarticCoefficient α β γ r :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    quarticSummand_nonneg hα hβ hγ _ _ _ _

/-- The pure linear term is one of the summands. -/
theorem quarticCoefficient_ge (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (r : ℕ) :
    α ^ r / r.factorial ≤ quarticCoefficient α β γ r := by
  have hnn := quarticSummand_nonneg (r := r) hα hβ hγ
  have hmem : r ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.lt_succ_self r)
  have hzero : 0 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.succ_pos r)
  calc
    α ^ r / r.factorial = quarticSummand α β γ r r 0 0 := by
      simp [quarticSummand, quarticTerm]
    _ ≤ ∑ d ∈ Finset.range (r + 1), quarticSummand α β γ r r 0 d :=
      Finset.single_le_sum (f := fun d => quarticSummand α β γ r r 0 d)
        (fun d _ => hnn r 0 d) hzero
    _ ≤ ∑ b ∈ Finset.range (r + 1), ∑ d ∈ Finset.range (r + 1), quarticSummand α β γ r r b d :=
      Finset.single_le_sum
        (f := fun b => ∑ d ∈ Finset.range (r + 1), quarticSummand α β γ r r b d)
        (fun b _ => Finset.sum_nonneg fun d _ => hnn r b d) hzero
    _ ≤ quarticCoefficient α β γ r :=
      Finset.single_le_sum
        (f := fun a => ∑ b ∈ Finset.range (r + 1), ∑ d ∈ Finset.range (r + 1),
          quarticSummand α β γ r a b d)
        (fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun d _ => hnn a b d) hmem

/-- Raising the linear exponent by one maps the summands of `x^r` into those of
`x^(r+1)`, at a cost of at most `(r+1)/α` each. -/
theorem quarticCoefficient_le_succ (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (r : ℕ) :
    α * quarticCoefficient α β γ r ≤
      ((r + 1 : ℕ) : ℚ) * quarticCoefficient α β γ (r + 1) := by
  have hnn := quarticSummand_nonneg hα hβ hγ
  have hterm : ∀ a b d, a ∈ Finset.range (r + 1) →
      α * quarticSummand α β γ r a b d ≤
        ((r + 1 : ℕ) : ℚ) * quarticSummand α β γ (r + 1) (a + 1) b d := by
    intro a b d ha
    have ha' : a + 1 ≤ r + 1 := Finset.mem_range.mp ha
    unfold quarticSummand
    by_cases h : a + 2 * b + 4 * d = r
    · have h' : (a + 1) + 2 * b + 4 * d = r + 1 := by omega
      rw [if_pos h, if_pos h', ← quarticTerm_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast ha' : ((a + 1 : ℕ) : ℚ) ≤ ((r + 1 : ℕ) : ℚ))
        (quarticTerm_nonneg hα hβ hγ _ _ _)
    · have h' : ¬ (a + 1) + 2 * b + 4 * d = r + 1 := by omega
      rw [if_neg h, if_neg h']
      simp
  unfold quarticCoefficient
  calc
    α * ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1), ∑ d ∈ Finset.range (r + 1),
        quarticSummand α β γ r a b d =
        ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1), ∑ d ∈ Finset.range (r + 1),
          α * quarticSummand α β γ r a b d := by
      simp only [Finset.mul_sum]
    _ ≤ ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1), ∑ d ∈ Finset.range (r + 1),
          ((r + 1 : ℕ) : ℚ) * quarticSummand α β γ (r + 1) (a + 1) b d := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro d _
      exact hterm a b d ha
    _ = ((r + 1 : ℕ) : ℚ) * ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1),
          ∑ d ∈ Finset.range (r + 1), quarticSummand α β γ (r + 1) (a + 1) b d := by
      simp only [Finset.mul_sum]
    _ ≤ ((r + 1 : ℕ) : ℚ) * ∑ a ∈ Finset.range (r + 1 + 1), ∑ b ∈ Finset.range (r + 1 + 1),
          ∑ d ∈ Finset.range (r + 1 + 1), quarticSummand α β γ (r + 1) a b d := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Finset.sum_range_succ' (fun a => ∑ b ∈ Finset.range (r + 1 + 1),
        ∑ d ∈ Finset.range (r + 1 + 1), quarticSummand α β γ (r + 1) a b d)]
      apply le_add_of_le_of_nonneg _
        (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun d _ => hnn _ _ _ _)
      apply Finset.sum_le_sum
      intro a _
      apply (Finset.sum_le_sum fun b _ => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_succ _)) (fun d _ _ => hnn _ _ _ _)).trans
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
        (fun b _ _ => Finset.sum_nonneg fun d _ => hnn _ _ _ _)

/-- A uniform bound for any finite backward shift. -/
theorem quarticCoefficient_shift_le (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (r h : ℕ) :
    α ^ h * quarticCoefficient α β γ r ≤
      ((r + h : ℕ) : ℚ) ^ h * quarticCoefficient α β γ (r + h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hs := quarticCoefficient_le_succ hα hβ hγ (r + h)
    have hC := quarticCoefficient_nonneg hα hβ hγ (r + h + 1)
    have hcast : ((r + h : ℕ) : ℚ) ≤ ((r + h + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.le_succ (r + h)
    calc
      α ^ (h + 1) * quarticCoefficient α β γ r =
          α * (α ^ h * quarticCoefficient α β γ r) := by ring
      _ ≤ α * (((r + h : ℕ) : ℚ) ^ h * quarticCoefficient α β γ (r + h)) :=
        mul_le_mul_of_nonneg_left ih hα
      _ = ((r + h : ℕ) : ℚ) ^ h * (α * quarticCoefficient α β γ (r + h)) := by ring
      _ ≤ ((r + h : ℕ) : ℚ) ^ h *
          (((r + h + 1 : ℕ) : ℚ) * quarticCoefficient α β γ (r + h + 1)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ ((r + h + 1 : ℕ) : ℚ) ^ h *
          (((r + h + 1 : ℕ) : ℚ) * quarticCoefficient α β γ (r + h + 1)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcast h)
          (by positivity)
      _ = ((r + (h + 1) : ℕ) : ℚ) ^ (h + 1) * quarticCoefficient α β γ (r + (h + 1)) := by
        rw [show r + (h + 1) = r + h + 1 by omega]
        ring

/-! ### The weighted critical coefficient -/

/-- The coefficient `C_r(s)` of `x^r` in `exp(x/2 + (1/24 + 2^s/8) x² + 2^s x⁴/384)`. -/
def weightedCriticalCoefficient (s r : ℕ) : ℚ :=
  quarticCoefficient (1 / 2) (1 / 24 + 2 ^ s / 8) (2 ^ s / 384) r

theorem weightedCriticalCoefficient_nonneg (s r : ℕ) : 0 ≤ weightedCriticalCoefficient s r :=
  quarticCoefficient_nonneg (by norm_num) (by positivity) (by positivity) r

theorem weightedCriticalCoefficient_pos (s r : ℕ) : 0 < weightedCriticalCoefficient s r :=
  (by positivity : (0 : ℚ) < (1 / 2) ^ r / r.factorial).trans_le
    (quarticCoefficient_ge (by norm_num) (by positivity) (by positivity) r)

theorem weightedCriticalCoefficient_shift_le (s r h : ℕ) :
    weightedCriticalCoefficient s r ≤
      (2 * ((r + h : ℕ) : ℚ)) ^ h * weightedCriticalCoefficient s (r + h) := by
  have hs := quarticCoefficient_shift_le (α := 1 / 2) (β := 1 / 24 + 2 ^ s / 8)
    (γ := 2 ^ s / 384) (by norm_num) (by positivity) (by positivity) r h
  unfold weightedCriticalCoefficient
  calc
    quarticCoefficient (1 / 2) (1 / 24 + 2 ^ s / 8) (2 ^ s / 384) r =
        2 ^ h * ((1 / 2) ^ h * quarticCoefficient (1 / 2) (1 / 24 + 2 ^ s / 8)
          (2 ^ s / 384) r) := by
      rw [← mul_assoc, ← mul_pow]
      norm_num
    _ ≤ 2 ^ h * (((r + h : ℕ) : ℚ) ^ h * quarticCoefficient (1 / 2) (1 / 24 + 2 ^ s / 8)
          (2 ^ s / 384) (r + h)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

/-- At `s = 0` the polynomial is `x/2 + x²/6 + x⁴/384`. -/
theorem weightedCriticalCoefficient_zero (r : ℕ) :
    weightedCriticalCoefficient 0 r = criticalCoefficient r := by
  unfold weightedCriticalCoefficient quarticCoefficient quarticSummand criticalCoefficient
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro d _
  split_ifs
  · unfold quarticTerm
    have hb : (1 / 24 + (2 : ℚ) ^ 0 / 8) = 1 / 6 := by norm_num
    have hd : ((2 : ℚ) ^ 0 / 384) = 1 / 384 := by norm_num
    rw [hb, hd, one_div_pow, one_div_pow, one_div_pow]
    field_simp
  · rfl

/-! ### The weighted Gaussian sum -/

/-- `G_r(s) = ∑_k [r choose k]_2 2^{sk}`. -/
def weightedGaussianSum (s r : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (r + 1), binaryGaussianCoefficient r k * 2 ^ (s * k)

theorem weightedGaussianSum_zero (r : ℕ) : weightedGaussianSum 0 r = binaryGaussianSum r := by
  simp [weightedGaussianSum, binaryGaussianSum]

theorem weightedGaussianSum_pos (s r : ℕ) : 0 < weightedGaussianSum s r := by
  unfold weightedGaussianSum
  apply Finset.sum_pos
  · intro k hk
    exact mul_pos (binaryGaussianCoefficient_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      (by positivity)
  · exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩

theorem weightedGaussianSum_upper (s r : ℕ) :
    (weightedGaussianSum s r : ℝ) ≤
      (r + 1) * eulerProduct⁻¹ * (2 : ℝ) ^ (((r : ℝ) + s) ^ 2 / 4) := by
  unfold weightedGaussianSum
  push_cast
  calc
    _ ≤ ∑ k ∈ Finset.range (r + 1), eulerProduct⁻¹ * (2 : ℝ) ^ (((r : ℝ) + s) ^ 2 / 4) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hb := binaryGaussianCoefficient_le_quadratic r k hkr
      calc
        (binaryGaussianCoefficient r k : ℝ) * (2 : ℝ) ^ (s * k) ≤
            (eulerProduct⁻¹ * (2 : ℝ) ^ (k * (r - k))) * (2 : ℝ) ^ (s * k) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
        _ = eulerProduct⁻¹ * (2 : ℝ) ^ ((k * (r - k) + s * k : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, pow_add]
          ring
        _ ≤ eulerProduct⁻¹ * (2 : ℝ) ^ (((r : ℝ) + s) ^ 2 / 4) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr euler_positive.le)
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast [Nat.cast_sub hkr]
          nlinarith [sq_nonneg ((k : ℝ) - ((r : ℝ) + s) / 2)]
    _ = _ := by simp; ring

theorem weightedGaussianSum_lower (s r : ℕ) :
    eulerProduct * (2 : ℝ) ^ (((r : ℝ) ^ 2 - 1) / 4 + (s : ℝ) * r / 2) ≤
      (weightedGaussianSum s r : ℝ) := by
  have hk : r - r / 2 ≤ r := Nat.sub_le r (r / 2)
  have hterm : eulerProduct * (2 : ℝ) ^ (((r : ℝ) ^ 2 - 1) / 4 + (s : ℝ) * r / 2) ≤
      (binaryGaussianCoefficient r (r - r / 2) : ℝ) * (2 : ℝ) ^ (s * (r - r / 2)) := by
    have hq := quadratic_le_binaryGaussianCoefficient r (r - r / 2) hk
    have hsub : r - (r - r / 2) = r / 2 := by omega
    rw [hsub] at hq
    have hg : (r - r / 2) * (r / 2) = gaussianPower r := by
      unfold gaussianPower
      ring
    have hgq := gaussianPower_quadratic r
    have hpar : ((r % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show r % 2 ≤ 1 by omega)
    have hhalf : (r : ℝ) ≤ 2 * ((r - r / 2 : ℕ) : ℝ) := by
      have h : r ≤ 2 * (r - r / 2) := by omega
      exact_mod_cast h
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    calc
      eulerProduct * (2 : ℝ) ^ (((r : ℝ) ^ 2 - 1) / 4 + (s : ℝ) * r / 2) ≤
          eulerProduct * (2 : ℝ) ^ (((gaussianPower r : ℕ) : ℝ) +
            ((s * (r - r / 2) : ℕ) : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ euler_positive.le
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [hgq]
        push_cast
        nlinarith
      _ = (eulerProduct * (2 : ℝ) ^ ((r - r / 2) * (r / 2))) * (2 : ℝ) ^ (s * (r - r / 2)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_natCast, ← hg]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hq (by positivity)
  apply hterm.trans
  unfold weightedGaussianSum
  push_cast
  apply Finset.single_le_sum
    (f := fun k : ℕ ↦ (binaryGaussianCoefficient r k : ℝ) * (2 : ℝ) ^ (s * k))
    (s := Finset.range (r + 1)) (a := r - r / 2)
  · intro k hk
    have hpos : (0 : ℚ) < binaryGaussianCoefficient r k :=
      binaryGaussianCoefficient_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hpos' : (0 : ℝ) ≤ (binaryGaussianCoefficient r k : ℝ) := by exact_mod_cast hpos.le
    exact mul_nonneg hpos' (by positivity)
  · exact Finset.mem_range.mpr (by omega)

/-- The weighted Gaussian ratio: the factor `2^{s²/4}` is the only loss against the
unweighted ratio, and the tilt `2^{-sh/2}` is kept. -/
theorem weightedGaussianRatio_le (s k h : ℕ) :
    (weightedGaussianSum s k : ℝ) / weightedGaussianSum s (k + h) ≤
      eulerProduct⁻¹ ^ 2 * (k + 1) *
        (2 : ℝ) ^ (-(h : ℝ) * k / 2 - (h : ℝ) ^ 2 / 4 - (s : ℝ) * h / 2 +
          (s : ℝ) ^ 2 / 4 + 1 / 4) := by
  have hφ := euler_positive
  have hl := weightedGaussianSum_lower s (k + h)
  have hu := weightedGaussianSum_upper s k
  have hG : 0 < (weightedGaussianSum s (k + h) : ℝ) := by
    exact_mod_cast weightedGaussianSum_pos s (k + h)
  calc
    _ ≤ ((k + 1) * eulerProduct⁻¹ * (2 : ℝ) ^ (((k : ℝ) + s) ^ 2 / 4)) /
        (eulerProduct * (2 : ℝ) ^ ((((k + h : ℕ) : ℝ) ^ 2 - 1) / 4 +
          (s : ℝ) * ((k + h : ℕ) : ℝ) / 2)) :=
      div_le_div₀ (by positivity) hu (by positivity) hl
    _ = _ := by
      have he : (2 : ℝ) ^ (((k : ℝ) + s) ^ 2 / 4) /
          (2 : ℝ) ^ ((((k + h : ℕ) : ℝ) ^ 2 - 1) / 4 + (s : ℝ) * ((k + h : ℕ) : ℝ) / 2) =
          (2 : ℝ) ^ (-(h : ℝ) * k / 2 - (h : ℝ) ^ 2 / 4 - (s : ℝ) * h / 2 +
            (s : ℝ) ^ 2 / 4 + 1 / 4) := by
        rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1
        push_cast
        ring
      calc
        _ = eulerProduct⁻¹ ^ 2 * ((k : ℝ) + 1) *
            ((2 : ℝ) ^ (((k : ℝ) + s) ^ 2 / 4) /
              (2 : ℝ) ^ ((((k + h : ℕ) : ℝ) ^ 2 - 1) / 4 +
                (s : ℝ) * ((k + h : ℕ) : ℝ) / 2)) := by
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
        _ = _ := by rw [he]

/-! ### The weighted benchmark -/

/-- `C_r(s) + ε 3^s C_{r-1}(s)/6`, with the shifted term absent at rank zero. -/
def weightedParityCoefficient (s ε r : ℕ) : ℚ :=
  weightedCriticalCoefficient s r +
    if ε = 1 ∧ 0 < r then 3 ^ s * weightedCriticalCoefficient s (r - 1) / 6 else 0

theorem critical_le_weightedParity (s ε r : ℕ) :
    weightedCriticalCoefficient s r ≤ weightedParityCoefficient s ε r := by
  unfold weightedParityCoefficient
  apply le_add_of_nonneg_right
  split_ifs
  · exact div_nonneg (mul_nonneg (by positivity) (weightedCriticalCoefficient_nonneg _ _))
      (by norm_num)
  · exact le_rfl

theorem weightedParityCoefficient_pos (s ε r : ℕ) : 0 < weightedParityCoefficient s ε r :=
  (weightedCriticalCoefficient_pos s r).trans_le (critical_le_weightedParity s ε r)

/-- `B_s(n) = n! G_m(s) (C_m(s) + η 3^s C_{m-1}(s)/6)`. -/
def weightedBenchmark (s n : ℕ) : ℝ :=
  (n.factorial : ℝ) * (weightedGaussianSum s (halfDegree n) : ℝ) *
    (weightedParityCoefficient s (parity n) (halfDegree n) : ℝ)

theorem weightedBenchmark_pos (s n : ℕ) : 0 < weightedBenchmark s n := by
  unfold weightedBenchmark
  have hG : (0 : ℝ) < weightedGaussianSum s (halfDegree n) := by
    exact_mod_cast weightedGaussianSum_pos s _
  have hC : (0 : ℝ) < weightedParityCoefficient s (parity n) (halfDegree n) := by
    exact_mod_cast weightedParityCoefficient_pos s _ _
  positivity

theorem weightedBenchmark_zero (n : ℕ) : weightedBenchmark 0 n = exactBenchmark n := by
  unfold weightedBenchmark exactBenchmark
  rw [weightedGaussianSum_zero]
  congr 2
  unfold weightedParityCoefficient parityCoefficient
  simp only [weightedCriticalCoefficient_zero, pow_zero, one_mul]

theorem coefficient_ratio_le (s ε M h : ℕ) :
    (weightedCriticalCoefficient s M : ℝ) / (weightedParityCoefficient s ε (M + h) : ℝ) ≤
      (2 * ((M + h : ℕ) : ℝ)) ^ h := by
  have hr : weightedCriticalCoefficient s M / weightedParityCoefficient s ε (M + h) ≤
      (2 * ((M + h : ℕ) : ℚ)) ^ h := by
    apply (div_le_iff₀ (weightedParityCoefficient_pos _ _ _)).mpr
    exact (weightedCriticalCoefficient_shift_le s M h).trans
      (mul_le_mul_of_nonneg_left (critical_le_weightedParity s ε (M + h)) (by positivity))
  exact_mod_cast hr

/-- Cross-parity factorial cancellation, as for the unweighted benchmark. -/
theorem factorial_benchmark_ratio (s N ε M : ℕ) (hε : ε ≤ 1) :
    (((2 * N + ε).factorial : ℝ) / (2 * M).factorial) *
        weightedBenchmark s (2 * M) / weightedBenchmark s (2 * N + ε) =
      ((weightedCriticalCoefficient s M : ℝ) / (weightedParityCoefficient s ε N : ℝ)) *
        ((weightedGaussianSum s M : ℝ) / (weightedGaussianSum s N : ℝ)) := by
  have hm : halfDegree (2 * M) = M := by unfold halfDegree; omega
  have hn : halfDegree (2 * N + ε) = N := by unfold halfDegree; omega
  have hpm : parity (2 * M) = 0 := by unfold parity; omega
  have hpn : parity (2 * N + ε) = ε := by unfold parity; omega
  unfold weightedBenchmark
  rw [hm, hn, hpm, hpn]
  have hzero : weightedParityCoefficient s 0 M = weightedCriticalCoefficient s M := by
    simp [weightedParityCoefficient]
  rw [hzero]
  have hfm : ((2 * M).factorial : ℝ) ≠ 0 := by positivity
  have hfn : ((2 * N + ε).factorial : ℝ) ≠ 0 := by positivity
  have hG : (weightedGaussianSum s N : ℝ) ≠ 0 := by
    exact_mod_cast (weightedGaussianSum_pos s N).ne'
  have hP : (weightedParityCoefficient s ε N : ℝ) ≠ 0 := by
    exact_mod_cast (weightedParityCoefficient_pos s ε N).ne'
  field_simp

end SymmetricSubgroupAsymptotics.OrderMoments

end
