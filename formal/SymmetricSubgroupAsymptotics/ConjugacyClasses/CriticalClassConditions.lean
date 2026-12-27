module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.CriticalNoncanonicalClasses
public import SymmetricSubgroupAsymptotics.Analysis.AsymptoticTransfer

@[expose] public section

/-!
# The conditions of the critical class bounds for large rank

Let `B` be the rigidity base of rank `R` and `t = B 2^{-R/16}`. For large `R`,
`B^{33} (24 R)^8 ≤ 2^{R/32}` (`eventually_rigidityBase_pow_le`). This gives the conditions of the
canonical and noncanonical class bounds (`rigidity_le_one`, `canonical_small_of_le`,
`noncanonical_small_of_le`) and bounds their errors by `2^{-R/64}` (`rigidity_error_le`,
`rigidityBase_pow_error_le`, `rank_error_le`). With `a = ⌊√R⌋/2`, also `72 (24R)^{256} ≤ 2^a`
for large `R` (`eventually_parameter_le`) and `2^{(a+1)^2/3} 2^{-3R/16} ≤ 2^{-R/64}` once
`R ≥ 25` (`parameter_error_le`).
-/

set_option autoImplicit false
noncomputable section
open Filter

namespace SymmetricSubgroupAsymptotics

/-- `c (n + 1)^k ≤ 2^{γ n}` for large `n`. -/
theorem eventually_mul_succ_pow_le_two_rpow {c : ℝ} (hc : 0 ≤ c) (k : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, c * ((n : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ (γ * n) := by
  filter_upwards [eventually_exponential_le_inv_rpow hγ ((k + 1 : ℕ) : ℝ),
    eventually_ge_atTop (max 1 ⌈c * 2 ^ k⌉₊)] with n hexp hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hcn : c * 2 ^ k ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  rw [Real.rpow_natCast] at hexp
  have hpow : (n : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (γ * n) := by
    have h2 : (2 : ℝ) ^ (-γ * n) = ((2 : ℝ) ^ (γ * n))⁻¹ := by
      rw [show -γ * (n : ℝ) = -(γ * n) by ring, Real.rpow_neg (by norm_num)]
    rw [h2, one_div, inv_le_inv₀ (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)] at hexp
    exact hexp
  calc
    c * ((n : ℝ) + 1) ^ k ≤ c * (2 * n) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k) hc
    _ = (c * 2 ^ k) * (n : ℝ) ^ k := by ring
    _ ≤ (n : ℝ) * (n : ℝ) ^ k := mul_le_mul_of_nonneg_right hcn (by positivity)
    _ = (n : ℝ) ^ (k + 1) := by ring
    _ ≤ _ := hpow

/-- `Nat.sqrt` tends to infinity. -/
theorem tendsto_nat_sqrt : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun N ↦ ⟨N * N, fun _ hR ↦ Nat.le_sqrt.mpr hR⟩

/-- For large `R`, `B^{33} (24 R)^8 ≤ 2^{R/32}`. -/
theorem eventually_rigidityBase_pow_le :
    ∀ᶠ R : ℕ in atTop, rigidityBase R ^ 33 * ((24 : ℝ) * R) ^ 8 ≤ (2 : ℝ) ^ ((R : ℝ) / 32) := by
  have hφ := euler_positive
  have hβ : 0 ≤ 8 * (1 + eulerProduct⁻¹) := by positivity
  filter_upwards [eventually_mul_succ_pow_le_two_rpow
    (mul_nonneg (pow_nonneg hβ 33) (by norm_num : (0 : ℝ) ≤ 24 ^ 8)) 41
    (by norm_num : (0 : ℝ) < 1 / 32)] with R hR
  have hB : rigidityBase R = 8 * (1 + eulerProduct⁻¹) * ((R : ℝ) + 1) := rfl
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  calc
    rigidityBase R ^ 33 * ((24 : ℝ) * R) ^ 8 ≤
        (8 * (1 + eulerProduct⁻¹) * ((R : ℝ) + 1)) ^ 33 * (24 * ((R : ℝ) + 1)) ^ 8 := by
      rw [hB]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) 8) (by positivity)
    _ = ((8 * (1 + eulerProduct⁻¹)) ^ 33 * 24 ^ 8) * ((R : ℝ) + 1) ^ 41 := by
      generalize (R : ℝ) + 1 = x
      generalize 8 * (1 + eulerProduct⁻¹) = b
      ring
    _ ≤ (2 : ℝ) ^ (1 / 32 * (R : ℝ)) := hR
    _ = _ := by rw [show (1 : ℝ) / 32 * R = R / 32 by ring]

section Conditions

variable {R : ℕ}

/-- The parts of the polynomial bound. -/
theorem rigidityBase_pow_mul_le (hR : 1 ≤ R)
    (hP : rigidityBase R ^ 33 * ((24 : ℝ) * R) ^ 8 ≤ (2 : ℝ) ^ ((R : ℝ) / 32))
    {i j : ℕ} (hi : i ≤ 33) (hj : j ≤ 8) :
    rigidityBase R ^ i * ((24 : ℝ) * R) ^ j ≤ (2 : ℝ) ^ ((R : ℝ) / 32) := by
  have hB := one_le_rigidityBase R
  have hX : (1 : ℝ) ≤ 24 * R := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  calc
    _ ≤ rigidityBase R ^ 33 * ((24 : ℝ) * R) ^ 8 :=
      mul_le_mul (pow_le_pow_right₀ hB hi) (pow_le_pow_right₀ hX hj) (by positivity)
        (by positivity)
    _ ≤ _ := hP

theorem two_rpow_mul_le {x y z : ℝ} (h : x + y ≤ z) :
    (2 : ℝ) ^ x * (2 : ℝ) ^ y ≤ (2 : ℝ) ^ z := by
  rw [← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- `t ≤ 1`. -/
theorem rigidity_le_one (hR : 1 ≤ R)
    (hP : rigidityBase R ^ 33 * ((24 : ℝ) * R) ^ 8 ≤ (2 : ℝ) ^ ((R : ℝ) / 32)) :
    rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16) ≤ 1 := by
  have h := rigidityBase_pow_mul_le hR hP (i := 1) (j := 0) (by norm_num) (by norm_num)
  rw [pow_one, pow_zero, mul_one] at h
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  calc
    _ ≤ (2 : ℝ) ^ ((R : ℝ) / 32) * (2 : ℝ) ^ (-(R : ℝ) / 16) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ (2 : ℝ) ^ (0 : ℝ) := two_rpow_mul_le (by linarith)
    _ = 1 := Real.rpow_zero 2

/-- If `x Y^4 ≤ 1`, then `x^{1/4} ≤ 1/Y`. -/
theorem rpow_quarter_le {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 < Y) (h : x * Y ^ 4 ≤ 1) :
    x ^ ((1 : ℝ) / 4) ≤ 1 / Y := by
  have h4 : (x ^ ((1 : ℝ) / 4)) ^ 4 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hx _) (by positivity) (by norm_num : (4 : ℕ) ≠ 0),
    h4, div_pow, one_pow, le_div_iff₀ (by positivity)]
  exact h

/-- `R · 12 · y ≤ 1/2` once `y ≤ 1/(24R)`. -/
theorem rank_mul_le_half (hR : 1 ≤ R) {y : ℝ} (hy : y ≤ 1 / (24 * R)) :
    (R : ℝ) * 12 * y ≤ 1 / 2 := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  calc
    (R : ℝ) * 12 * y ≤ (R : ℝ) * 12 * (1 / (24 * R)) :=
      mul_le_mul_of_nonneg_left hy (by positivity)
    _ = 1 / 2 := by
      rw [mul_one_div, div_eq_iff (by positivity)]
      ring

/-- The condition `12 R t^{1/4} ≤ 1/2` of the canonical class bound. -/
theorem canonical_small_of_le (hR : 1 ≤ R)
    (hP : rigidityBase R ^ 33 * ((24 : ℝ) * R) ^ 8 ≤ (2 : ℝ) ^ ((R : ℝ) / 32)) :
    (R : ℝ) * 12 * (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 4) ≤ 1 / 2 := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hB := one_le_rigidityBase R
  have h := rigidityBase_pow_mul_le hR hP (i := 1) (j := 4) (by norm_num) (by norm_num)
  rw [pow_one] at h
  apply rank_mul_le_half hR
  apply rpow_quarter_le (mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _))
    (by positivity)
  calc
    rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16) * (24 * (R : ℝ)) ^ 4 =
        rigidityBase R * (24 * (R : ℝ)) ^ 4 * (2 : ℝ) ^ (-(R : ℝ) / 16) := by ring
    _ ≤ (2 : ℝ) ^ ((R : ℝ) / 32) * (2 : ℝ) ^ (-(R : ℝ) / 16) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ (2 : ℝ) ^ (0 : ℝ) := two_rpow_mul_le (by linarith)
    _ = 1 := Real.rpow_zero 2

/-- `(t^{1/4} 2^{R/128})^4 = t 2^{R/32}`. -/
theorem largeRelationBase_pow_four (R : ℕ) :
    largeRelationBase R ^ 4 =
      rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16) * (2 : ℝ) ^ ((R : ℝ) / 32) := by
  have hB : 0 ≤ rigidityBase R := le_trans zero_le_one (one_le_rigidityBase R)
  have ht0 : 0 ≤ rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16) :=
    mul_nonneg hB (Real.rpow_nonneg (by norm_num) _)
  unfold largeRelationBase
  rw [mul_pow, ← Real.rpow_natCast ((rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 4)),
    ← Real.rpow_mul ht0, ← Real.rpow_natCast ((2 : ℝ) ^ ((R : ℝ) / 128)),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have e1 : (1 : ℝ) / 4 * ((4 : ℕ) : ℝ) = 1 := by norm_num
  have e2 : (R : ℝ) / 128 * ((4 : ℕ) : ℝ) = R / 32 := by push_cast; ring
  rw [e1, e2, Real.rpow_one]

/-- The condition `12 R (t^{1/4} 2^{R/128})^{1/2} ≤ 1/2` of the noncanonical class bound. -/
theorem noncanonical_small_of_le (hR : 1 ≤ R)
    (hP : rigidityBase R ^ 33 * ((24 : ℝ) * R) ^ 8 ≤ (2 : ℝ) ^ ((R : ℝ) / 32)) :
    (R : ℝ) * 12 * Real.sqrt (largeRelationBase R) ≤ 1 / 2 := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hX : (0 : ℝ) < 24 * R := by positivity
  have hs0 := largeRelationBase_nonneg R
  have h := rigidityBase_pow_mul_le hR hP (i := 1) (j := 8) (by norm_num) (by norm_num)
  rw [pow_one] at h
  -- `s (24R)^2 ≤ 1`, from its fourth power.
  have h4 : (largeRelationBase R * (24 * (R : ℝ)) ^ 2) ^ 4 ≤ 1 := by
    calc
      (largeRelationBase R * (24 * (R : ℝ)) ^ 2) ^ 4 =
          rigidityBase R * (24 * (R : ℝ)) ^ 8 *
            ((2 : ℝ) ^ (-(R : ℝ) / 16) * (2 : ℝ) ^ ((R : ℝ) / 32)) := by
        rw [mul_pow (largeRelationBase R), largeRelationBase_pow_four]
        ring
      _ ≤ (2 : ℝ) ^ ((R : ℝ) / 32) *
            ((2 : ℝ) ^ (-(R : ℝ) / 16) * (2 : ℝ) ^ ((R : ℝ) / 32)) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = (2 : ℝ) ^ ((R : ℝ) / 32) * (2 : ℝ) ^ (-(R : ℝ) / 16) * (2 : ℝ) ^ ((R : ℝ) / 32) := by
        ring
      _ ≤ (2 : ℝ) ^ (-(R : ℝ) / 32) * (2 : ℝ) ^ ((R : ℝ) / 32) :=
        mul_le_mul_of_nonneg_right (two_rpow_mul_le (by linarith)) (by positivity)
      _ ≤ (2 : ℝ) ^ (0 : ℝ) := two_rpow_mul_le (by linarith)
      _ = 1 := Real.rpow_zero 2
  have h1 : largeRelationBase R * (24 * (R : ℝ)) ^ 2 ≤ 1 :=
    (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).mp h4
  have hs : largeRelationBase R ≤ (1 / (24 * (R : ℝ))) ^ 2 := by
    rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
    exact h1
  apply rank_mul_le_half hR
  calc
    Real.sqrt (largeRelationBase R) ≤ Real.sqrt ((1 / (24 * (R : ℝ))) ^ 2) := Real.sqrt_le_sqrt hs
    _ = 1 / (24 * (R : ℝ)) := Real.sqrt_sq (by positivity)

/-- `B t^{1/2} ≤ 2^{-R/64}`. -/
theorem rigidity_error_le (hR : 1 ≤ R)
    (hP : rigidityBase R ^ 33 * ((24 : ℝ) * R) ^ 8 ≤ (2 : ℝ) ^ ((R : ℝ) / 32)) :
    rigidityBase R * (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 2) ≤
      (2 : ℝ) ^ (-(R : ℝ) / 64) := by
  have hB := one_le_rigidityBase R
  have ht0 : 0 ≤ rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _)
  have h := rigidityBase_pow_mul_le hR hP (i := 3) (j := 0) (by norm_num) (by norm_num)
  rw [pow_zero, mul_one] at h
  have h2 : ((rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 2)) ^ 2 =
      rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]
    norm_num
  have h64 : ((2 : ℝ) ^ (-(R : ℝ) / 64)) ^ 2 = (2 : ℝ) ^ (-(R : ℝ) / 32) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  rw [← pow_le_pow_iff_left₀ (mul_nonneg (by linarith) (Real.rpow_nonneg ht0 _))
    (Real.rpow_nonneg (by norm_num) _) (by norm_num : (2 : ℕ) ≠ 0), mul_pow, h2, h64]
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  calc
    rigidityBase R ^ 2 * (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) =
        rigidityBase R ^ 3 * (2 : ℝ) ^ (-(R : ℝ) / 16) := by ring
    _ ≤ (2 : ℝ) ^ ((R : ℝ) / 32) * (2 : ℝ) ^ (-(R : ℝ) / 16) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := two_rpow_mul_le (by linarith)

/-- `B^{33} 2^{-3R/16} ≤ 2^{-R/64}`. -/
theorem rigidityBase_pow_error_le (hR : 1 ≤ R)
    (hP : rigidityBase R ^ 33 * ((24 : ℝ) * R) ^ 8 ≤ (2 : ℝ) ^ ((R : ℝ) / 32)) :
    rigidityBase R ^ 33 * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) ≤ (2 : ℝ) ^ (-(R : ℝ) / 64) := by
  have h := rigidityBase_pow_mul_le hR hP (i := 33) (j := 0) (by norm_num) (by norm_num)
  rw [pow_zero, mul_one] at h
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  calc
    _ ≤ (2 : ℝ) ^ ((R : ℝ) / 32) * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := two_rpow_mul_le (by linarith)

/-- `R 2^{-R/2} ≤ 2^{-R/64}`. -/
theorem rank_error_le (hR : 1 ≤ R)
    (hP : rigidityBase R ^ 33 * ((24 : ℝ) * R) ^ 8 ≤ (2 : ℝ) ^ ((R : ℝ) / 32)) :
    (R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2) ≤ (2 : ℝ) ^ (-(R : ℝ) / 64) := by
  have h := rigidityBase_pow_mul_le hR hP (i := 0) (j := 1) (by norm_num) (by norm_num)
  rw [pow_zero, one_mul, pow_one] at h
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  calc
    _ ≤ (2 : ℝ) ^ ((R : ℝ) / 32) * (2 : ℝ) ^ (-(R : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := two_rpow_mul_le (by linarith)

end Conditions

/-- The parameter `a = ⌊√R⌋/2` of the noncanonical class bound. -/
def criticalClassParameter (R : ℕ) : ℝ := (Nat.sqrt R : ℝ) / 2

/-- For large `R`, `72 (24R)^{256} ≤ 2^a`. -/
theorem eventually_parameter_le :
    ∀ᶠ R : ℕ in atTop, 72 * ((24 : ℝ) * R) ^ 256 ≤ (2 : ℝ) ^ criticalClassParameter R := by
  have h := tendsto_nat_sqrt.eventually (eventually_mul_succ_pow_le_two_rpow
    (by norm_num : (0 : ℝ) ≤ 72 * 24 ^ 256) 512 (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [h] with R hR
  have hsq : (R : ℝ) ≤ ((Nat.sqrt R : ℝ) + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt R
    have h' : R ≤ (Nat.sqrt R + 1) * (Nat.sqrt R + 1) := this.le
    calc
      (R : ℝ) ≤ (((Nat.sqrt R + 1) * (Nat.sqrt R + 1) : ℕ) : ℝ) := by exact_mod_cast h'
      _ = _ := by push_cast; ring
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  calc
    72 * ((24 : ℝ) * R) ^ 256 ≤ 72 * (24 * ((Nat.sqrt R : ℝ) + 1) ^ 2) ^ 256 := by
      gcongr
    _ = 72 * 24 ^ 256 * ((Nat.sqrt R : ℝ) + 1) ^ 512 := by
      generalize (Nat.sqrt R : ℝ) + 1 = x
      ring
    _ ≤ (2 : ℝ) ^ (1 / 2 * (Nat.sqrt R : ℝ)) := hR
    _ = _ := by
      unfold criticalClassParameter
      rw [show (1 : ℝ) / 2 * (Nat.sqrt R : ℝ) = (Nat.sqrt R : ℝ) / 2 by ring]

/-- `2^{(a+1)^2/3} 2^{-3R/16} ≤ 2^{-R/64}` once `R ≥ 25`. -/
theorem parameter_error_le {R : ℕ} (hR : 25 ≤ R) :
    (2 : ℝ) ^ ((criticalClassParameter R + 1) ^ 2 / 3) * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) ≤
      (2 : ℝ) ^ (-(R : ℝ) / 64) := by
  apply two_rpow_mul_le
  unfold criticalClassParameter
  have hs5 : 5 ≤ Nat.sqrt R := Nat.le_sqrt.mpr (by omega)
  have hs : (Nat.sqrt R : ℝ) * Nat.sqrt R ≤ R := by exact_mod_cast Nat.sqrt_le R
  have hs5' : (5 : ℝ) ≤ Nat.sqrt R := by exact_mod_cast hs5
  nlinarith [mul_nonneg (sub_nonneg.mpr hs5') (sub_nonneg.mpr hs5')]

end SymmetricSubgroupAsymptotics
