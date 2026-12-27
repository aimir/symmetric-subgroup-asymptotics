module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.EvenCriticalClassAsymptotic
public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedCoefficientExpansion
public import SymmetricSubgroupAsymptotics.GroupTheory.WeightedCounting
public import SymmetricSubgroupAsymptotics.Counting.FullProjection

@[expose] public section

/-!
# Class coefficients of the exceptional profiles

The class weights of the critical profiles of rank `R` sum to `c̃_R`, the coefficient of `x^R` in
`exp(x + 7x^2/6 + x^4/12)`. Two partial sums of the class weights are small against `c̃_R`:

* the class weights of the profiles without a block of `2^{1+4}_+`, the coefficient of `x^R` in a
  series bounded by `exp(x + 7x^2/6)`, are `O(2^{-R/8} c̃_R)` (`noEightClassCoefficient_le`);
* the class weights times `2^{c_2} 4^{v_4}`, the coefficient of `x^R` in a series bounded by
  `exp(2x + 5x^2/3 + x^4/12)`, are `e^{O(√R)} c̃_R`, so with the ratio `G_{R-1}/G_R = O(2^{-R/2})`
  they are `O(2^{-R/8} c̃_R G_R / G_{R-1})` (`abelianClassCoefficient_le`).

Both come from the Cauchy bound at the radius `L/2`, where `L = (48R)^{1/4}` is the saddle point
of the first order coefficients, and the lower bound for `c̃_R = 2^R C_R(1)` given by the
expansion `weightedParityCoefficient_log_expansion` of `log C_R(1)`.
-/

set_option autoImplicit false
noncomputable section

open Filter

namespace SymmetricSubgroupAsymptotics

open OrderMoments

/-- The sum of the class weights of the profiles of rank `R` without a block of `2^{1+4}_+`. -/
def noEightClassCoefficient (R : ℕ) : ℝ :=
  ∑ p ∈ criticalProfiles R, if p.e8 = 0 then (p.classWeight : ℝ) else 0

/-- The sum of the class weights of the profiles of rank `R` times `2^{c_2} 4^{v_4}`. -/
def abelianClassCoefficient (R : ℕ) : ℝ :=
  ∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) * 2 ^ p.c2 * 4 ^ p.v4

theorem noEightClassCoefficient_nonneg (R : ℕ) : 0 ≤ noEightClassCoefficient R :=
  Finset.sum_nonneg fun p _ ↦ by
    split_ifs
    · exact classWeight_nonneg p
    · exact le_rfl

theorem abelianClassCoefficient_nonneg (R : ℕ) : 0 ≤ abelianClassCoefficient R :=
  Finset.sum_nonneg fun p _ ↦ by
    have := classWeight_nonneg p
    positivity

/-! ### The Cauchy bounds -/

theorem classWeight_mul_pow_eq (p : CriticalProfile) (α β y : ℝ) :
    (p.classWeight : ℝ) * α ^ p.c2 * β ^ p.v4 * y ^ p.rank =
      (α * y) ^ p.c2 / (p.c2.factorial : ℝ) * ((β * y ^ 2 / 6) ^ p.v4 / (p.v4.factorial : ℝ)) *
        ((y ^ 2) ^ p.d8 / (p.d8.factorial : ℝ)) * ((y ^ 4 / 12) ^ p.e8 / (p.e8.factorial : ℝ)) := by
  unfold CriticalProfile.classWeight CriticalProfile.rank
  push_cast
  simp only [pow_add, pow_mul, div_pow, mul_pow]
  field_simp

theorem noEightClass_term_eq (p : CriticalProfile) (y : ℝ) :
    (if p.e8 = 0 then (p.classWeight : ℝ) else 0) * y ^ p.rank =
      y ^ p.c2 / (p.c2.factorial : ℝ) * ((y ^ 2 / 6) ^ p.v4 / (p.v4.factorial : ℝ)) *
        ((y ^ 2) ^ p.d8 / (p.d8.factorial : ℝ)) * ((0 : ℝ) ^ p.e8 / (p.e8.factorial : ℝ)) := by
  by_cases h : p.e8 = 0
  · rw [if_pos h]
    have e := classWeight_mul_pow_eq p 1 1 y
    simp only [one_pow, mul_one, one_mul] at e
    rw [e, h]
    simp
  · rw [if_neg h, zero_mul, zero_pow h, zero_div, mul_zero]

/-- The Cauchy bound for the profiles without a block of `2^{1+4}_+`. -/
theorem noEightClassCoefficient_mul_pow_le (R : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    noEightClassCoefficient R * y ^ R ≤ Real.exp (y + y ^ 2 / 6 + y ^ 2) := by
  unfold noEightClassCoefficient
  rw [Finset.sum_mul]
  calc
    _ = ∑ p ∈ criticalProfiles R, y ^ p.c2 / (p.c2.factorial : ℝ) *
        ((y ^ 2 / 6) ^ p.v4 / (p.v4.factorial : ℝ)) * ((y ^ 2) ^ p.d8 / (p.d8.factorial : ℝ)) *
          ((0 : ℝ) ^ p.e8 / (p.e8.factorial : ℝ)) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [← (mem_criticalProfiles R p).mp hp]
      exact noEightClass_term_eq p y
    _ ≤ Real.exp (y + y ^ 2 / 6 + y ^ 2 + 0) :=
      profile_sum_le_exp R hy (by positivity) (by positivity) le_rfl
    _ = _ := by rw [add_zero]

/-- The Cauchy bound for the class weights times `2^{c_2} 4^{v_4}`. -/
theorem abelianClassCoefficient_mul_pow_le (R : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    abelianClassCoefficient R * y ^ R ≤
      Real.exp (2 * y + 4 * y ^ 2 / 6 + y ^ 2 + y ^ 4 / 12) := by
  unfold abelianClassCoefficient
  rw [Finset.sum_mul]
  calc
    _ = ∑ p ∈ criticalProfiles R, (2 * y) ^ p.c2 / (p.c2.factorial : ℝ) *
        ((4 * y ^ 2 / 6) ^ p.v4 / (p.v4.factorial : ℝ)) *
          ((y ^ 2) ^ p.d8 / (p.d8.factorial : ℝ)) *
            ((y ^ 4 / 12) ^ p.e8 / (p.e8.factorial : ℝ)) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [← (mem_criticalProfiles R p).mp hp]
      exact classWeight_mul_pow_eq p 2 4 y
    _ ≤ _ := profile_sum_le_exp R (by positivity) (by positivity) (by positivity) (by positivity)

/-! ### The lower bound for `c̃_R` -/

theorem one_le_weightedScale_one {R : ℕ} (hR : 1 ≤ R) : 1 ≤ weightedScale 1 R := by
  have h4 := weightedScale_pow_four 1 R
  have hL0 := weightedScale_nonneg 1 R
  unfold weightedQuartic at h4
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  by_contra hlt
  have hlt' := not_le.mp hlt
  have : weightedScale 1 R ^ 4 < 1 := pow_lt_one₀ hL0 hlt' (by norm_num)
  norm_num at h4
  linarith

theorem weightedScale_one_pow_four (R : ℕ) : weightedScale 1 R ^ 4 = 48 * R := by
  have h4 := weightedScale_pow_four 1 R
  unfold weightedQuartic at h4
  norm_num at h4
  linarith

theorem weightedLogMain_one_zero (R : ℕ) :
    weightedLogMain 1 0 R = weightedScale 1 R / 2 + 7 / 24 * weightedScale 1 R ^ 2 + R / 4 -
      R * Real.log (weightedScale 1 R) - 49 / 24 - Real.log (8 * Real.pi * R) / 2 := by
  unfold weightedLogMain weightedQuadratic weightedQuartic
  push_cast
  ring

/-- `c̃_R (L/2)^R ≥ exp(L/2 + 7L^2/24 + R/4 - 49/24 - log(8πR)/2 - K)` at `L = (48R)^{1/4}`. -/
theorem classCoefficient_mul_pow_lower :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ R : ℕ, N ≤ R →
      Real.exp (weightedScale 1 R / 2 + 7 / 24 * weightedScale 1 R ^ 2 + R / 4 - 49 / 24 -
          Real.log (8 * Real.pi * R) / 2 - K) ≤
        classCoefficient R * (weightedScale 1 R / 2) ^ R := by
  obtain ⟨K, N, h⟩ := weightedParityCoefficient_log_expansion 1 0 (by norm_num)
  refine ⟨|K|, abs_nonneg K, max N 1, le_max_right _ _, fun R hR ↦ ?_⟩
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR
  have hL1 := one_le_weightedScale_one hR1
  have hL0 : 0 < weightedScale 1 R := lt_of_lt_of_le one_pos hL1
  have hlog := h R (le_trans (le_max_left _ _) hR)
  have hpar : weightedParityCoefficient 1 0 R = weightedCriticalCoefficient 1 R := by
    unfold weightedParityCoefficient
    rw [if_neg (show ¬ ((0 : ℕ) = 1 ∧ 0 < R) from fun h ↦ absurd h.1 (by norm_num)), add_zero]
  rw [hpar] at hlog
  have hw : (0 : ℝ) < weightedCriticalCoefficient 1 R := by
    exact_mod_cast weightedCriticalCoefficient_pos 1 R
  have hKL : K / weightedScale 1 R ≤ |K| := by
    calc K / weightedScale 1 R ≤ |K| / weightedScale 1 R :=
          div_le_div_of_nonneg_right (le_abs_self K) hL0.le
      _ ≤ |K| := div_le_self (abs_nonneg K) hL1
  have hlow : weightedLogMain 1 0 R - |K| ≤ Real.log (weightedCriticalCoefficient 1 R : ℝ) := by
    linarith [(abs_le.mp hlog).1]
  have hexp : Real.exp (weightedLogMain 1 0 R - |K|) ≤ (weightedCriticalCoefficient 1 R : ℝ) := by
    calc Real.exp (weightedLogMain 1 0 R - |K|) ≤
          Real.exp (Real.log (weightedCriticalCoefficient 1 R : ℝ)) := Real.exp_le_exp.mpr hlow
      _ = _ := Real.exp_log hw
  have hpowL : weightedScale 1 R ^ R = Real.exp (R * Real.log (weightedScale 1 R)) := by
    rw [Real.exp_nat_mul, Real.exp_log hL0]
  have hcoef : classCoefficient R * (weightedScale 1 R / 2) ^ R =
      (weightedCriticalCoefficient 1 R : ℝ) * weightedScale 1 R ^ R := by
    have h2 : (2 : ℝ) ^ R ≠ 0 := by positivity
    rw [classCoefficient_eq, orderProfileCoefficient_eq, div_pow]
    field_simp
  rw [hcoef, hpowL]
  calc _ = Real.exp (weightedLogMain 1 0 R - |K|) *
        Real.exp (R * Real.log (weightedScale 1 R)) := by
        rw [← Real.exp_add, weightedLogMain_one_zero]
        congr 1
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le

/-- If `A y^R ≤ exp P` and `exp Q ≤ C y^R` with `y > 0`, then `A ≤ exp(P - Q) C`. -/
theorem le_exp_sub_mul_of_bounds {A C y P Q : ℝ} (hy : 0 < y) (hA : A * y ≤ Real.exp P)
    (hC : Real.exp Q ≤ C * y) : A ≤ Real.exp (P - Q) * C := by
  have h : A * y ≤ (Real.exp (P - Q) * C) * y := by
    calc A * y ≤ Real.exp P := hA
      _ = Real.exp (P - Q) * Real.exp Q := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (P - Q) * (C * y) := mul_le_mul_of_nonneg_left hC (Real.exp_pos _).le
      _ = _ := by ring
  exact le_of_mul_le_mul_right h hy

theorem exp_log_half_le {R : ℕ} (hR : 1 ≤ R) :
    Real.exp (Real.log (8 * Real.pi * R) / 2) ≤ 8 * Real.pi * R := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h1 : (1 : ℝ) ≤ 8 * Real.pi * R := by nlinarith [Real.pi_gt_three]
  have hlog : 0 ≤ Real.log (8 * Real.pi * R) := Real.log_nonneg h1
  calc Real.exp (Real.log (8 * Real.pi * R) / 2) ≤ Real.exp (Real.log (8 * Real.pi * R)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = _ := Real.exp_log (by linarith)

/-! ### The two ratios -/

/-- The class weights of the profiles without a block of `2^{1+4}_+` are `O(2^{-R/8} c̃_R)`. -/
theorem noEightClassCoefficient_le :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      noEightClassCoefficient R ≤ D * (2 : ℝ) ^ (-(1 / 8) * (R : ℝ)) * classCoefficient R := by
  obtain ⟨K, hK, N₁, hN₁, hlow⟩ := classCoefficient_mul_pow_lower
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (eventually_rank_mul_exponential_le (by norm_num : (0 : ℝ) < 1 / 4))
  refine ⟨8 * Real.pi * Real.exp (49 / 24 + K), by positivity, max N₁ N₂, fun R hR ↦ ?_⟩
  have hR1 : 1 ≤ R := le_trans hN₁ (le_trans (le_max_left _ _) hR)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hL1 : 1 ≤ weightedScale 1 R := one_le_weightedScale_one hR1
  have hy : 0 < weightedScale 1 R / 2 := by linarith
  have hy0 : 0 < (weightedScale 1 R / 2) ^ R := pow_pos hy R
  have hA := noEightClassCoefficient_mul_pow_le R hy.le
  have hC := hlow R (le_trans (le_max_left _ _) hR)
  have hmain := le_exp_sub_mul_of_bounds hy0 hA hC
  set L := weightedScale 1 R with hL
  have hP : (L / 2 + (L / 2) ^ 2 / 6 + (L / 2) ^ 2) -
      (L / 2 + 7 / 24 * L ^ 2 + R / 4 - 49 / 24 - Real.log (8 * Real.pi * R) / 2 - K) =
      -(R : ℝ) / 4 + (49 / 24 + K) + Real.log (8 * Real.pi * R) / 2 := by ring
  rw [hP, Real.exp_add, Real.exp_add] at hmain
  -- `e^{-R/4} ≤ 2^{-R/4}` and `R 2^{-R/4} ≤ 2^{-R/8}`
  have h2 : Real.exp (-(R : ℝ) / 4) ≤ (2 : ℝ) ^ (-(1 / 4) * (R : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have := Real.log_two_lt_d9
    nlinarith
  have h3 := hN₂ R (le_trans (le_max_right _ _) hR)
  have h4 : (2 : ℝ) ^ (-(1 / 4 / 2) * (R : ℝ)) = (2 : ℝ) ^ (-(1 / 8) * (R : ℝ)) := by norm_num
  rw [h4] at h3
  have h5 := exp_log_half_le hR1
  have hc := (classCoefficient_pos R).le
  have hE := Real.exp_pos (49 / 24 + K)
  calc noEightClassCoefficient R ≤ Real.exp (-(R : ℝ) / 4) * Real.exp (49 / 24 + K) *
        Real.exp (Real.log (8 * Real.pi * R) / 2) * classCoefficient R := hmain
    _ ≤ (2 : ℝ) ^ (-(1 / 4) * (R : ℝ)) * Real.exp (49 / 24 + K) * (8 * Real.pi * R) *
        classCoefficient R :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right h2 hE.le) h5
          (Real.exp_pos _).le (by positivity)) hc
    _ = 8 * Real.pi * Real.exp (49 / 24 + K) * ((R : ℝ) * (2 : ℝ) ^ (-(1 / 4) * (R : ℝ))) *
        classCoefficient R := by ring
    _ ≤ 8 * Real.pi * Real.exp (49 / 24 + K) * (2 : ℝ) ^ (-(1 / 8) * (R : ℝ)) *
        classCoefficient R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) hc

/-- The class weights times `2^{c_2} 4^{v_4}`, times `G_{R-1}`, are `O(2^{-R/8} c̃_R G_R)`. -/
theorem abelianClassCoefficient_le :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      abelianClassCoefficient R * binarySubspaceCount (R - 1) ≤
        D * (2 : ℝ) ^ (-(1 / 8) * (R : ℝ)) * (classCoefficient R * binarySubspaceCount R) := by
  obtain ⟨K, hK, N₁, hN₁, hlow⟩ := classCoefficient_mul_pow_lower
  obtain ⟨C₂, hC₂, N₂, -, hpred⟩ := binarySubspaceCount_predecessor_ratio
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
    (eventually_rank_mul_exponential_le (by norm_num : (0 : ℝ) < 7 / 16))
  refine ⟨8 * Real.pi * Real.exp (1 / 2 + 120 + 49 / 24 + K) * C₂, by positivity,
    max N₁ (max N₂ N₃), fun R hR ↦ ?_⟩
  have hR1 : 1 ≤ R := le_trans hN₁ (le_trans (le_max_left _ _) hR)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hL1 : 1 ≤ weightedScale 1 R := one_le_weightedScale_one hR1
  have hL4 : weightedScale 1 R ^ 4 = 48 * R := weightedScale_one_pow_four R
  have hy : 0 < weightedScale 1 R / 2 := by linarith
  have hy0 : 0 < (weightedScale 1 R / 2) ^ R := pow_pos hy R
  have hA := abelianClassCoefficient_mul_pow_le R hy.le
  have hC := hlow R (le_trans (le_max_left _ _) hR)
  have hmain := le_exp_sub_mul_of_bounds hy0 hA hC
  set L := weightedScale 1 R with hL
  -- the exponent is at most `R/160 + 1/2 + 120 + 49/24 + K + log(8πR)/2`
  have hsq1 : L / 2 ≤ L ^ 2 / 8 + 1 / 2 := by nlinarith [sq_nonneg (L - 2)]
  have hsq2 : L ^ 2 ≤ R / 40 + 480 := by nlinarith [sq_nonneg (L ^ 2 - 960)]
  have hP : (2 * (L / 2) + 4 * (L / 2) ^ 2 / 6 + (L / 2) ^ 2 + (L / 2) ^ 4 / 12) -
      (L / 2 + 7 / 24 * L ^ 2 + R / 4 - 49 / 24 - Real.log (8 * Real.pi * R) / 2 - K) ≤
      (R : ℝ) / 160 + (1 / 2 + 120 + 49 / 24 + K) + Real.log (8 * Real.pi * R) / 2 := by
    have h4 : (L / 2) ^ 4 / 12 = (R : ℝ) / 4 := by
      have : (L / 2) ^ 4 = L ^ 4 / 16 := by ring
      rw [this, hL4]
      ring
    rw [h4]
    linarith
  have hexp := Real.exp_le_exp.mpr hP
  rw [Real.exp_add, Real.exp_add] at hexp
  have hc := (classCoefficient_pos R).le
  have h1 : Real.exp ((R : ℝ) / 160) ≤ (2 : ℝ) ^ ((R : ℝ) / 16) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have := Real.log_two_gt_d9
    nlinarith
  have h5 := exp_log_half_le hR1
  have hE := Real.exp_pos (1 / 2 + 120 + 49 / 24 + K)
  have hratio : abelianClassCoefficient R ≤
      8 * Real.pi * Real.exp (1 / 2 + 120 + 49 / 24 + K) *
        ((R : ℝ) * (2 : ℝ) ^ ((R : ℝ) / 16)) * classCoefficient R := by
    calc abelianClassCoefficient R ≤ _ := hmain
      _ ≤ Real.exp ((R : ℝ) / 160) * Real.exp (1 / 2 + 120 + 49 / 24 + K) *
          Real.exp (Real.log (8 * Real.pi * R) / 2) * classCoefficient R :=
          mul_le_mul_of_nonneg_right hexp hc
      _ ≤ (2 : ℝ) ^ ((R : ℝ) / 16) * Real.exp (1 / 2 + 120 + 49 / 24 + K) *
          (8 * Real.pi * R) * classCoefficient R :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right h1 hE.le) h5
            (Real.exp_pos _).le (by positivity)) hc
      _ = _ := by ring
  have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
  have hG' : (0 : ℝ) ≤ binarySubspaceCount (R - 1) := Nat.cast_nonneg _
  have hpr := hpred R (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR))
  rw [div_le_iff₀ hG] at hpr
  have h6 : (2 : ℝ) ^ ((R : ℝ) / 16) * (2 : ℝ) ^ (-(R : ℝ) / 2) =
      (2 : ℝ) ^ (-(7 / 16) * (R : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have h7 := hN₃ R (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR))
  have h8 : (2 : ℝ) ^ (-(7 / 16 / 2) * (R : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 8) * (R : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hab0 := abelianClassCoefficient_nonneg R
  calc abelianClassCoefficient R * binarySubspaceCount (R - 1) ≤
        (8 * Real.pi * Real.exp (1 / 2 + 120 + 49 / 24 + K) *
            ((R : ℝ) * (2 : ℝ) ^ ((R : ℝ) / 16)) * classCoefficient R) *
          (C₂ * (2 : ℝ) ^ (-(R : ℝ) / 2) * binarySubspaceCount R) :=
        mul_le_mul hratio hpr hG' (by positivity)
    _ = 8 * Real.pi * Real.exp (1 / 2 + 120 + 49 / 24 + K) * C₂ *
          ((R : ℝ) * ((2 : ℝ) ^ ((R : ℝ) / 16) * (2 : ℝ) ^ (-(R : ℝ) / 2))) *
          (classCoefficient R * binarySubspaceCount R) := by ring
    _ = 8 * Real.pi * Real.exp (1 / 2 + 120 + 49 / 24 + K) * C₂ *
          ((R : ℝ) * (2 : ℝ) ^ (-(7 / 16) * (R : ℝ))) *
          (classCoefficient R * binarySubspaceCount R) := by rw [h6]
    _ ≤ 8 * Real.pi * Real.exp (1 / 2 + 120 + 49 / 24 + K) * C₂ *
          (2 : ℝ) ^ (-(1 / 8) * (R : ℝ)) * (classCoefficient R * binarySubspaceCount R) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h7.trans h8) (by positivity))
          (mul_nonneg hc hG.le)

end SymmetricSubgroupAsymptotics
