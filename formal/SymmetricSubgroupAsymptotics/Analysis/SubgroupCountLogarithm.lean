module

public import SymmetricSubgroupAsymptotics.Analysis.Constants

@[expose] public section

/-!
# The logarithm of the number of subgroups

`logb_subgroupCount_of_T3` deduces from T3 that
`log₂ s_n = n²/16 + (7/8) n log₂ n + O(n)`. The elementary benchmark `M_n` of T3 is an explicit
product, and `abs_logb_elementaryBenchmark_sub_le` bounds its logarithm.
-/

set_option autoImplicit false

noncomputable section

namespace SymmetricSubgroupAsymptotics

/-- The natural logarithm of the elementary benchmark `M_n`, factor by factor. -/
theorem log_elementaryBenchmark_eq_sum (n : ℕ) (hn : n ≠ 0) :
    Real.log (elementaryBenchmark n) =
      Real.log (residueConstant n) + 3 * (parity n : ℝ) / 8 * Real.log n +
        (n : ℝ) ^ 2 / 16 * Real.log 2 +
        (n : ℝ) / 8 * (7 * Real.log n - Real.log (48 * (2 : ℝ) ^ parity n * Real.exp 7)) +
        (2 * Real.sqrt ((n : ℝ) / 3) + (48 * (n : ℝ)) ^ (1 / 4 : ℝ) / 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hR : 0 < residueConstant n := residue_positive n
  have hC : 0 < 48 * (2 : ℝ) ^ parity n * Real.exp 7 := by positivity
  have hD : 0 < (n : ℝ) ^ 7 / (48 * (2 : ℝ) ^ parity n * Real.exp 7) := by positivity
  unfold elementaryBenchmark
  rw [if_neg hn]
  rw [Real.log_mul, Real.log_mul, Real.log_mul, Real.log_mul, Real.log_rpow hn0,
    Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_rpow hD, Real.log_exp,
    Real.log_div (by positivity) hC.ne', Real.log_pow]
  · push_cast
    ring
  all_goals positivity

/-- The residue constants have bounded logarithms. -/
theorem abs_log_residueConstant_le (n : ℕ) :
    |Real.log (residueConstant n)| ≤
      |Real.log (residueConstant 0)| + |Real.log (residueConstant 1)| +
        |Real.log (residueConstant 2)| + |Real.log (residueConstant 3)| := by
  have hmod : residueConstant n = residueConstant (n % 4) := by
    unfold residueConstant
    rw [Nat.mod_mod]
  have h0 := abs_nonneg (Real.log (residueConstant 0))
  have h1 := abs_nonneg (Real.log (residueConstant 1))
  have h2 := abs_nonneg (Real.log (residueConstant 2))
  have h3 := abs_nonneg (Real.log (residueConstant 3))
  rw [hmod]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  interval_cases (n % 4) <;> linarith

/-- `log₂ M_n = n²/16 + (7/8) n log₂ n + O(n)`. -/
theorem abs_logb_elementaryBenchmark_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      |Real.logb 2 (elementaryBenchmark n) -
          ((n : ℝ) ^ 2 / 16 + 7 / 8 * (n : ℝ) * Real.logb 2 n)| ≤ C * n := by
  set M0 : ℝ := |Real.log (residueConstant 0)| + |Real.log (residueConstant 1)| +
    |Real.log (residueConstant 2)| + |Real.log (residueConstant 3)| with hM0
  have hM0nn : 0 ≤ M0 := by positivity
  refine ⟨2 * M0 + 80, by linarith, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢
    linarith
  have hlog2pos : (0 : ℝ) < Real.log 2 := by linarith
  have hl2 : Real.log 2 ≠ 0 := hlog2pos.ne'
  -- the error term, before division by `log 2`
  set X : ℝ := Real.log (residueConstant n) + 3 * (parity n : ℝ) / 8 * Real.log n -
      (n : ℝ) / 8 * Real.log (48 * (2 : ℝ) ^ parity n * Real.exp 7) +
      (2 * Real.sqrt ((n : ℝ) / 3) + (48 * (n : ℝ)) ^ (1 / 4 : ℝ) / 2) with hX
  have hdiff : Real.logb 2 (elementaryBenchmark n) -
      ((n : ℝ) ^ 2 / 16 + 7 / 8 * (n : ℝ) * Real.logb 2 n) = X / Real.log 2 := by
    simp only [Real.logb]
    rw [log_elementaryBenchmark_eq_sum n hn0, hX]
    field_simp
    ring
  -- bounds for each term of `X`
  have hR : |Real.log (residueConstant n)| ≤ M0 := abs_log_residueConstant_le n
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlogn : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos hnpos
    linarith
  have hpar0 : (0 : ℝ) ≤ parity n := Nat.cast_nonneg _
  have hpar1 : (parity n : ℝ) ≤ 1 := by
    have : parity n ≤ 1 := by unfold parity; omega
    exact_mod_cast this
  have hC1 : (1 : ℝ) ≤ 48 * (2 : ℝ) ^ parity n * Real.exp 7 := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ parity n := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ Real.exp 7 := Real.one_le_exp (by norm_num)
    nlinarith
  have hlogC0 : 0 ≤ Real.log (48 * (2 : ℝ) ^ parity n * Real.exp 7) := Real.log_nonneg hC1
  have hlogC : Real.log (48 * (2 : ℝ) ^ parity n * Real.exp 7) ≤ 104 := by
    have hpow : (2 : ℝ) ^ parity n ≤ 2 := by
      have : parity n ≤ 1 := by unfold parity; omega
      calc (2 : ℝ) ^ parity n ≤ 2 ^ 1 := pow_le_pow_right₀ (by norm_num) this
        _ = 2 := by norm_num
    have hpos : 0 < 48 * (2 : ℝ) ^ parity n := by positivity
    rw [Real.log_mul hpos.ne' (Real.exp_pos 7).ne', Real.log_exp]
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hsqrt0 : 0 ≤ Real.sqrt ((n : ℝ) / 3) := Real.sqrt_nonneg _
  have hsqrt : Real.sqrt ((n : ℝ) / 3) ≤ n := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hroot0 : 0 ≤ (48 * (n : ℝ)) ^ (1 / 4 : ℝ) := by positivity
  have hroot : (48 * (n : ℝ)) ^ (1 / 4 : ℝ) ≤ 48 * n := by
    calc (48 * (n : ℝ)) ^ (1 / 4 : ℝ) ≤ (48 * (n : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = 48 * n := Real.rpow_one _
  have hXabs : |X| ≤ M0 + 40 * n := by
    rw [hX, abs_le]
    have hRl := (abs_le.mp hR).1
    have hRu := (abs_le.mp hR).2
    have p1 := mul_nonneg hpar0 hlogn0
    have p2 := mul_nonneg (sub_nonneg.mpr hpar1) hlogn0
    have p3 := mul_nonneg hnpos.le hlogC0
    have p4 := mul_nonneg hnpos.le (sub_nonneg.mpr hlogC)
    have p5 := mul_nonneg hpar0 (sub_nonneg.mpr hlogn)
    constructor
    · nlinarith
    · nlinarith
  rw [hdiff, abs_div, abs_of_pos hlog2pos, div_le_iff₀ hlog2pos]
  have q1 : (0 : ℝ) ≤ (2 * M0 + 80) * n := by positivity
  have q2 := mul_nonneg q1 (by linarith : (0 : ℝ) ≤ Real.log 2 - 1 / 2)
  have q3 := mul_nonneg hM0nn (by linarith : (0 : ℝ) ≤ n - 1)
  nlinarith

/-- `log₂ s_n = n²/16 + (7/8) n log₂ n + O(n)`, from T3. -/
theorem logb_subgroupCount_of_T3 (hT3 : T3) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |Real.logb 2 (subgroupCount n) -
          ((n : ℝ) ^ 2 / 16 + 7 / 8 * (n : ℝ) * Real.logb 2 n)| ≤ C * n := by
  obtain ⟨K, hK, N0, -, hT⟩ := hT3
  obtain ⟨C0, hC0, hM⟩ := abs_logb_elementaryBenchmark_sub_le
  refine ⟨C0 + 1, by linarith, max N0 (max 1366 (⌈16 * K ^ 2⌉₊ + 1)), ?_⟩
  intro n hn
  have hnN0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn1366 : 1366 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnK : ⌈16 * K ^ 2⌉₊ + 1 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn1 : 1 ≤ n := by omega
  have hnr : (1366 : ℝ) ≤ n := by exact_mod_cast hn1366
  have hnpos : (0 : ℝ) < n := by linarith
  have hnKr : 16 * K ^ 2 ≤ n := by
    have h1 : 16 * K ^ 2 ≤ (⌈16 * K ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈16 * K ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hnK
    push_cast at h2
    linarith
  -- the remainder of T3 is at most `1/4`
  have hsqrt : 4 * K ≤ Real.sqrt n := by
    rw [show 4 * K = Real.sqrt ((4 * K) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsqrtpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hrem : K / Real.sqrt n ≤ 1 / 4 := by
    rw [div_le_iff₀ hsqrtpos]
    linarith
  -- the first correction is at most `1/4`
  have hroot : (16 : ℝ) ≤ (48 * (n : ℝ)) ^ (1 / 4 : ℝ) := by
    have h16 : (16 : ℝ) = ((16 : ℝ) ^ (4 : ℕ)) ^ ((4 : ℕ) : ℝ)⁻¹ := by
      rw [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
    rw [h16, show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by positivity)
  have hcorr : |firstCorrection n| ≤ 1 / 4 := by
    unfold firstCorrection
    have hpar0 : (0 : ℝ) ≤ parity n := Nat.cast_nonneg _
    have hpar1 : (parity n : ℝ) ≤ 1 := by
      have : parity n ≤ 1 := by unfold parity; omega
      exact_mod_cast this
    have hrootpos : (0 : ℝ) < (48 * (n : ℝ)) ^ (1 / 4 : ℝ) := by linarith
    rw [abs_div, abs_of_pos hrootpos, div_le_iff₀ hrootpos, abs_le]
    constructor <;> nlinarith
  have hT' := hT n hnN0
  have hratio : |(subgroupCount n : ℝ) / elementaryBenchmark n - 1| ≤ 1 / 2 := by
    have habs := abs_le.mp hT'
    have hc := abs_le.mp hcorr
    rw [abs_le]
    constructor <;> linarith [habs.1, habs.2, hc.1, hc.2]
  have hMpos : 0 < elementaryBenchmark n := elementary_positive n
  set x := (subgroupCount n : ℝ) / elementaryBenchmark n with hx
  have hxl : 1 / 2 ≤ x := by linarith [(abs_le.mp hratio).1]
  have hxu : x ≤ 2 := by linarith [(abs_le.mp hratio).2]
  have hxpos : 0 < x := by linarith
  have hs : (subgroupCount n : ℝ) = x * elementaryBenchmark n := by
    rw [hx]; field_simp
  have hlogx : |Real.logb 2 x| ≤ 1 := by
    rw [abs_le]
    constructor
    · have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hxl
      have : Real.logb 2 (1 / 2 : ℝ) = -1 := by
        rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
      linarith
    · have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) hxpos hxu
      rw [Real.logb_self_eq_one (by norm_num)] at h
      exact h
  have hMn := hM n hn1
  rw [hs, Real.logb_mul hxpos.ne' hMpos.ne']
  have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  calc |Real.logb 2 x + Real.logb 2 (elementaryBenchmark n) -
        ((n : ℝ) ^ 2 / 16 + 7 / 8 * (n : ℝ) * Real.logb 2 n)|
      ≤ |Real.logb 2 x| + |Real.logb 2 (elementaryBenchmark n) -
          ((n : ℝ) ^ 2 / 16 + 7 / 8 * (n : ℝ) * Real.logb 2 n)| := by
        rw [add_sub_assoc]; exact abs_add_le _ _
    _ ≤ 1 + C0 * n := add_le_add hlogx hMn
    _ ≤ (C0 + 1) * n := by nlinarith

end SymmetricSubgroupAsymptotics
