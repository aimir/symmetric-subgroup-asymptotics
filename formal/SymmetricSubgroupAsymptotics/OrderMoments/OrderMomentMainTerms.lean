module

public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedCoefficientExpansion
public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedGaussianRatio

@[expose] public section

/-!
# The ratios `B_1(n)/B_0(n)` and `B_2(n)/B_0(n)`

For `n = 2m + ε` with `ε ∈ {0, 1}`, `log(B_1(n)/B_0(n)) = meanLogMain ε m + O(n^{-1/4})` and
`log(B_2(n)/B_0(n)) = varianceLogMain ε m + O(n^{-1/4})`
(`log_weightedBenchmark_ratio_one`, `log_weightedBenchmark_ratio_two`). The main terms are the
logarithms of the formulas of the corollary on the mean and variance of `|G|`: with
`θ_z = ∑_u 2^{-(u+z)²}`,
* `meanLogMain ε m = (-1)^m log(θ_{1/2}/θ_0) + ((3m+1)/4) log 2 + (7/√2 - 4)√(m/6) +
  ((2^{-1/4} - 1)/2)(96m)^{1/4} - 17/24 + ε log(3·2^{-1/4})`,
* `varianceLogMain ε m = ((3m+2)/2) log 2 + (5/2)√(m/6) + ((2^{-1/2} - 1)/2)(96m)^{1/4} - 35/16 +
  ε log(9·2^{-1/2})`.

They are `log(G_m(s)/G_m(0)) + log(P_{s,ε,m}/P_{0,ε,m})` with the main terms of
`WeightedGaussianRatio` and `WeightedCoefficientExpansion` (`weightedLogMain_one_sub`,
`weightedLogMain_two_sub`).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Filter

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-- The logarithm of the main term of the mean of `|G|`. -/
def meanLogMain (ε m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * Real.log (binaryTheta (1 / 2) / binaryTheta 0) +
    (3 * (m : ℝ) + 1) / 4 * Real.log 2 +
    (7 / Real.sqrt 2 - 4) * Real.sqrt ((m : ℝ) / 6) +
    ((2 : ℝ) ^ (-(1 / 4 : ℝ)) - 1) / 2 * (96 * (m : ℝ)) ^ (1 / 4 : ℝ) - 17 / 24 +
    ε * Real.log (3 * (2 : ℝ) ^ (-(1 / 4 : ℝ)))

/-- The logarithm of the main term of the variance of `|G|`. -/
def varianceLogMain (ε m : ℕ) : ℝ :=
  (3 * (m : ℝ) + 2) / 2 * Real.log 2 + 5 / 2 * Real.sqrt ((m : ℝ) / 6) +
    ((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1) / 2 * (96 * (m : ℝ)) ^ (1 / 4 : ℝ) - 35 / 16 +
    ε * Real.log (9 * (2 : ℝ) ^ (-(1 / 2 : ℝ)))

/-! ### Values of the scales -/

theorem two_rpow_neg_half : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
  rw [Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]

theorem two_rpow_neg_half_sq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by
  rw [two_rpow_neg_half, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

theorem two_rpow_neg_quarter_sq : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (Real.sqrt 2)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← two_rpow_neg_half]
  congr 1
  norm_num

theorem sqrt_ninetySix_mul (m : ℕ) :
    Real.sqrt (96 * (m : ℝ)) = 24 * Real.sqrt ((m : ℝ) / 6) := by
  rw [show (96 : ℝ) * m = 24 ^ 2 * ((m : ℝ) / 6) by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

theorem ninetySix_rpow_quarter_sq (m : ℕ) :
    ((96 * (m : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 = 24 * Real.sqrt ((m : ℝ) / 6) := by
  rw [← sqrt_ninetySix_mul, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  congr 1
  norm_num

theorem weightedScale_zero (m : ℕ) : weightedScale 0 m = (96 * (m : ℝ)) ^ (1 / 4 : ℝ) := by
  unfold weightedScale weightedQuartic
  congr 1
  ring

theorem weightedScale_one (m : ℕ) :
    weightedScale 1 m = (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (96 * (m : ℝ)) ^ (1 / 4 : ℝ) := by
  unfold weightedScale weightedQuartic
  rw [show (m : ℝ) / (4 * (2 ^ 1 / 384)) = 2⁻¹ * (96 * m) by ring,
    Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by norm_num),
    ← Real.rpow_neg (by norm_num)]

theorem weightedScale_two (m : ℕ) :
    weightedScale 2 m = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (96 * (m : ℝ)) ^ (1 / 4 : ℝ) := by
  unfold weightedScale weightedQuartic
  have h4 : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 4 = 1 / 4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, two_rpow_neg_half_sq]
    norm_num
  rw [show (m : ℝ) / (4 * (2 ^ 2 / 384)) = ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 4 * (96 * m) by
      rw [h4]
      ring,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  norm_num

/-! ### The main-term identities -/

/-- `log(G_m(1)/G_m(0)) + log(P_{1,ε,m}/P_{0,ε,m})` has main term `meanLogMain ε m`. -/
theorem weightedLogMain_one_sub (ε m : ℕ) (hm : 0 < m) :
    weightedLogMain 1 ε m - weightedLogMain 0 ε m + gaussianOneMain m = meanLogMain ε m := by
  have hq : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  have hw : (0 : ℝ) < (96 * (m : ℝ)) ^ (1 / 4 : ℝ) := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hq2 := two_rpow_neg_quarter_sq
  have hw2 := ninetySix_rpow_quarter_sq m
  have hlogq : Real.log ((2 : ℝ) ^ (-(1 / 4 : ℝ))) = -(1 / 4) * Real.log 2 :=
    Real.log_rpow (by norm_num) _
  have hlog3q : Real.log (3 * (2 : ℝ) ^ (-(1 / 4 : ℝ))) =
      Real.log 3 + Real.log ((2 : ℝ) ^ (-(1 / 4 : ℝ))) :=
    Real.log_mul (by norm_num) hq.ne'
  have hA1 : Real.log (weightedShift 1 * weightedScale 1 m) =
      -Real.log 2 + Real.log ((2 : ℝ) ^ (-(1 / 4 : ℝ))) +
        Real.log ((96 * (m : ℝ)) ^ (1 / 4 : ℝ)) := by
    rw [weightedScale_one, show weightedShift 1 = 2⁻¹ by norm_num [weightedShift],
      Real.log_mul (by norm_num) (mul_pos hq hw).ne', Real.log_mul hq.ne' hw.ne', Real.log_inv]
    ring
  have hA0 : Real.log (weightedShift 0 * weightedScale 0 m) =
      -Real.log 2 - Real.log 3 + Real.log ((96 * (m : ℝ)) ^ (1 / 4 : ℝ)) := by
    rw [weightedScale_zero, show weightedShift 0 = (2 * 3)⁻¹ by norm_num [weightedShift],
      Real.log_mul (by norm_num) hw.ne', Real.log_inv, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hL1 : Real.log (weightedScale 1 m) =
      Real.log ((2 : ℝ) ^ (-(1 / 4 : ℝ))) + Real.log ((96 * (m : ℝ)) ^ (1 / 4 : ℝ)) := by
    rw [weightedScale_one, Real.log_mul hq.ne' hw.ne']
  have hb1 : weightedQuadratic 1 = 7 / 24 := by norm_num [weightedQuadratic]
  have hb0 : weightedQuadratic 0 = 1 / 6 := by norm_num [weightedQuadratic]
  have hc1 : weightedQuartic 1 = 1 / 192 := by norm_num [weightedQuartic]
  have hc0 : weightedQuartic 0 = 1 / 384 := by norm_num [weightedQuartic]
  unfold weightedLogMain gaussianOneMain meanLogMain
  rw [hA1, hA0, hL1, weightedScale_zero, weightedScale_one, hb1, hb0, hc1, hc0, hlog3q]
  linear_combination (7 / 24 * ((96 * (m : ℝ)) ^ (1 / 4 : ℝ)) ^ 2) * hq2 +
    (7 / 24 * (Real.sqrt 2)⁻¹ - 1 / 6) * hw2 - (m : ℝ) * hlogq

/-- `log(G_m(2)/G_m(0)) + log(P_{2,ε,m}/P_{0,ε,m})` has main term `varianceLogMain ε m`. -/
theorem weightedLogMain_two_sub (ε m : ℕ) (hm : 0 < m) :
    weightedLogMain 2 ε m - weightedLogMain 0 ε m + (m + 1) * Real.log 2 =
      varianceLogMain ε m := by
  have hq : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hw : (0 : ℝ) < (96 * (m : ℝ)) ^ (1 / 4 : ℝ) := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hq2 := two_rpow_neg_half_sq
  have hw2 := ninetySix_rpow_quarter_sq m
  have hlogq : Real.log ((2 : ℝ) ^ (-(1 / 2 : ℝ))) = -(1 / 2) * Real.log 2 :=
    Real.log_rpow (by norm_num) _
  have hlog9q : Real.log (9 * (2 : ℝ) ^ (-(1 / 2 : ℝ))) =
      2 * Real.log 3 + Real.log ((2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
    rw [Real.log_mul (by norm_num) hq.ne', show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hA2 : Real.log (weightedShift 2 * weightedScale 2 m) =
      Real.log 3 - Real.log 2 + Real.log ((2 : ℝ) ^ (-(1 / 2 : ℝ))) +
        Real.log ((96 * (m : ℝ)) ^ (1 / 4 : ℝ)) := by
    rw [weightedScale_two, show weightedShift 2 = 3 / 2 by norm_num [weightedShift],
      Real.log_mul (by norm_num) (mul_pos hq hw).ne', Real.log_mul hq.ne' hw.ne',
      Real.log_div (by norm_num) (by norm_num)]
    ring
  have hA0 : Real.log (weightedShift 0 * weightedScale 0 m) =
      -Real.log 2 - Real.log 3 + Real.log ((96 * (m : ℝ)) ^ (1 / 4 : ℝ)) := by
    rw [weightedScale_zero, show weightedShift 0 = (2 * 3)⁻¹ by norm_num [weightedShift],
      Real.log_mul (by norm_num) hw.ne', Real.log_inv, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hL2 : Real.log (weightedScale 2 m) =
      Real.log ((2 : ℝ) ^ (-(1 / 2 : ℝ))) + Real.log ((96 * (m : ℝ)) ^ (1 / 4 : ℝ)) := by
    rw [weightedScale_two, Real.log_mul hq.ne' hw.ne']
  have hb2 : weightedQuadratic 2 = 13 / 24 := by norm_num [weightedQuadratic]
  have hb0 : weightedQuadratic 0 = 1 / 6 := by norm_num [weightedQuadratic]
  have hc2 : weightedQuartic 2 = 1 / 96 := by norm_num [weightedQuartic]
  have hc0 : weightedQuartic 0 = 1 / 384 := by norm_num [weightedQuartic]
  unfold weightedLogMain varianceLogMain
  rw [hA2, hA0, hL2, weightedScale_zero, weightedScale_two, hb2, hb0, hc2, hc0, hlog9q]
  linear_combination (13 / 24 * ((96 * (m : ℝ)) ^ (1 / 4 : ℝ)) ^ 2) * hq2 +
    (13 / 48 - 1 / 6) * hw2 - (m : ℝ) * hlogq

/-! ### The error terms -/

theorem rpow_quarter_le_of_le_pow_four {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ y ^ 4) :
    x ^ (1 / 4 : ℝ) ≤ y := by
  calc x ^ (1 / 4 : ℝ) ≤ (y ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hx h (by norm_num)
    _ = y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
      norm_num

/-- `n^{1/4} ≤ L_s(⌊n/2⌋)` for `s ≤ 2` and `n ≥ 2`. -/
theorem rpow_quarter_le_weightedScale {s n : ℕ} (hs : s ≤ 2) (hn : 2 ≤ n) :
    (n : ℝ) ^ (1 / 4 : ℝ) ≤ weightedScale s (n / 2) := by
  unfold weightedScale weightedQuartic
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  have h2s : (2 : ℝ) ^ s ≤ 4 := by
    calc (2 : ℝ) ^ s ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hs
      _ = 4 := by norm_num
  have hm : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
    have : n ≤ 3 * (n / 2) := by omega
    exact_mod_cast this
  rw [le_div_iff₀ (by positivity)]
  have hm0 : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2s (Nat.cast_nonneg (α := ℝ) n)]

/-- `n^{1/4} ≤ ⌊n/2⌋ + 1`. -/
theorem rpow_quarter_le_half_succ (n : ℕ) : (n : ℝ) ^ (1 / 4 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) + 1 := by
  apply rpow_quarter_le_of_le_pow_four (by positivity) (by positivity)
  have h : n ≤ 2 * (n / 2) + 1 := by omega
  have h' : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h
  have hm : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by positivity
  nlinarith [pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4]

theorem div_le_mul_rpow_neg_quarter {K L : ℝ} {n : ℕ} (hn : 0 < n)
    (hL : (n : ℝ) ^ (1 / 4 : ℝ) ≤ L) : K / L ≤ |K| * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hn' : (0 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hL0 : 0 < L := hn'.trans_le hL
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
  calc K / L ≤ |K| / L := div_le_div_of_nonneg_right (le_abs_self K) hL0.le
    _ ≤ |K| / (n : ℝ) ^ (1 / 4 : ℝ) := div_le_div_of_nonneg_left (abs_nonneg K) hn' hL

theorem log_weightedBenchmark_div (s n : ℕ) :
    Real.log (weightedBenchmark s n / weightedBenchmark 0 n) =
      Real.log (weightedGaussianSum s (n / 2) : ℝ) -
        Real.log (binaryGaussianSum (n / 2) : ℝ) +
        (Real.log (weightedParityCoefficient s (n % 2) (n / 2) : ℝ) -
          Real.log (weightedParityCoefficient 0 (n % 2) (n / 2) : ℝ)) := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hG : (0 : ℝ) < weightedGaussianSum s (n / 2) := by
    exact_mod_cast weightedGaussianSum_pos _ _
  have hg : (0 : ℝ) < binaryGaussianSum (n / 2) := by exact_mod_cast binaryGaussianSum_pos _
  have hP : (0 : ℝ) < weightedParityCoefficient s (n % 2) (n / 2) := by
    exact_mod_cast weightedParityCoefficient_pos _ _ _
  have hP0 : (0 : ℝ) < weightedParityCoefficient 0 (n % 2) (n / 2) := by
    exact_mod_cast weightedParityCoefficient_pos _ _ _
  unfold weightedBenchmark halfDegree parity
  rw [weightedGaussianSum_zero, Real.log_div (mul_pos (mul_pos hf hG) hP).ne'
      (mul_pos (mul_pos hf hg) hP0).ne',
    Real.log_mul (mul_pos hf hG).ne' hP.ne', Real.log_mul (mul_pos hf hg).ne' hP0.ne',
    Real.log_mul hf.ne' hG.ne', Real.log_mul hf.ne' hg.ne']
  ring

/-- `log(B_1(n)/B_0(n)) = meanLogMain (n mod 2) ⌊n/2⌋ + O(n^{-1/4})`. -/
theorem log_weightedBenchmark_ratio_one :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |Real.log (weightedBenchmark 1 n / weightedBenchmark 0 n) -
          meanLogMain (n % 2) (n / 2)| ≤ K * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨KG, NG, hG⟩ := log_weightedGaussianSum_one
  obtain ⟨K10, N10, h10⟩ := weightedParityCoefficient_log_expansion 1 0 (by norm_num)
  obtain ⟨K11, N11, h11⟩ := weightedParityCoefficient_log_expansion 1 1 le_rfl
  obtain ⟨K00, N00, h00⟩ := weightedParityCoefficient_log_expansion 0 0 (by norm_num)
  obtain ⟨K01, N01, h01⟩ := weightedParityCoefficient_log_expansion 0 1 le_rfl
  refine ⟨|KG| + (|K10| + |K11|) + (|K00| + |K01|),
    2 * (NG + N10 + N11 + N00 + N01 + 1), ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  rw [log_weightedBenchmark_div, ← weightedLogMain_one_sub (n % 2) (n / 2) (by omega)]
  set m := n / 2 with hmdef
  set ε := n % 2 with hεdef
  have hmG : NG ≤ m := by omega
  have hP1 : |Real.log (weightedParityCoefficient 1 ε m) - weightedLogMain 1 ε m| ≤
      (|K10| + |K11|) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hL := rpow_quarter_le_weightedScale (s := 1) (by norm_num) hn2
    rcases Nat.lt_or_ge ε 1 with h | h
    · have hε0 : ε = 0 := by omega
      rw [hε0]
      refine (h10 m (by omega)).trans ((div_le_mul_rpow_neg_quarter hn0 hL).trans ?_)
      gcongr
      linarith [abs_nonneg K11]
    · have hε1 : ε = 1 := by omega
      rw [hε1]
      refine (h11 m (by omega)).trans ((div_le_mul_rpow_neg_quarter hn0 hL).trans ?_)
      gcongr
      linarith [abs_nonneg K10]
  have hP0 : |Real.log (weightedParityCoefficient 0 ε m) - weightedLogMain 0 ε m| ≤
      (|K00| + |K01|) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hL := rpow_quarter_le_weightedScale (s := 0) (by norm_num) hn2
    rcases Nat.lt_or_ge ε 1 with h | h
    · have hε0 : ε = 0 := by omega
      rw [hε0]
      refine (h00 m (by omega)).trans ((div_le_mul_rpow_neg_quarter hn0 hL).trans ?_)
      gcongr
      linarith [abs_nonneg K01]
    · have hε1 : ε = 1 := by omega
      rw [hε1]
      refine (h01 m (by omega)).trans ((div_le_mul_rpow_neg_quarter hn0 hL).trans ?_)
      gcongr
      linarith [abs_nonneg K00]
  have hGm : |Real.log (weightedGaussianSum 1 m : ℝ) - Real.log (binaryGaussianSum m : ℝ) -
      gaussianOneMain m| ≤ |KG| * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    refine (hG m hmG).trans ?_
    exact div_le_mul_rpow_neg_quarter hn0 (rpow_quarter_le_half_succ n)
  have a1 := abs_le.mp hP1
  have a2 := abs_le.mp hP0
  have a3 := abs_le.mp hGm
  rw [abs_le]
  constructor <;> linarith

/-- `log(B_2(n)/B_0(n)) = varianceLogMain (n mod 2) ⌊n/2⌋ + O(n^{-1/4})`. -/
theorem log_weightedBenchmark_ratio_two :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |Real.log (weightedBenchmark 2 n / weightedBenchmark 0 n) -
          varianceLogMain (n % 2) (n / 2)| ≤ K * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨KG, NG, hG⟩ := log_weightedGaussianSum_two
  obtain ⟨K20, N20, h20⟩ := weightedParityCoefficient_log_expansion 2 0 (by norm_num)
  obtain ⟨K21, N21, h21⟩ := weightedParityCoefficient_log_expansion 2 1 le_rfl
  obtain ⟨K00, N00, h00⟩ := weightedParityCoefficient_log_expansion 0 0 (by norm_num)
  obtain ⟨K01, N01, h01⟩ := weightedParityCoefficient_log_expansion 0 1 le_rfl
  refine ⟨|KG| + (|K20| + |K21|) + (|K00| + |K01|),
    2 * (NG + N20 + N21 + N00 + N01 + 1), ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  rw [log_weightedBenchmark_div, ← weightedLogMain_two_sub (n % 2) (n / 2) (by omega)]
  set m := n / 2 with hmdef
  set ε := n % 2 with hεdef
  have hmG : NG ≤ m := by omega
  have hP2 : |Real.log (weightedParityCoefficient 2 ε m) - weightedLogMain 2 ε m| ≤
      (|K20| + |K21|) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hL := rpow_quarter_le_weightedScale (s := 2) le_rfl hn2
    rcases Nat.lt_or_ge ε 1 with h | h
    · have hε0 : ε = 0 := by omega
      rw [hε0]
      refine (h20 m (by omega)).trans ((div_le_mul_rpow_neg_quarter hn0 hL).trans ?_)
      gcongr
      linarith [abs_nonneg K21]
    · have hε1 : ε = 1 := by omega
      rw [hε1]
      refine (h21 m (by omega)).trans ((div_le_mul_rpow_neg_quarter hn0 hL).trans ?_)
      gcongr
      linarith [abs_nonneg K20]
  have hP0 : |Real.log (weightedParityCoefficient 0 ε m) - weightedLogMain 0 ε m| ≤
      (|K00| + |K01|) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hL := rpow_quarter_le_weightedScale (s := 0) (by norm_num) hn2
    rcases Nat.lt_or_ge ε 1 with h | h
    · have hε0 : ε = 0 := by omega
      rw [hε0]
      refine (h00 m (by omega)).trans ((div_le_mul_rpow_neg_quarter hn0 hL).trans ?_)
      gcongr
      linarith [abs_nonneg K01]
    · have hε1 : ε = 1 := by omega
      rw [hε1]
      refine (h01 m (by omega)).trans ((div_le_mul_rpow_neg_quarter hn0 hL).trans ?_)
      gcongr
      linarith [abs_nonneg K00]
  have hGm : |Real.log (weightedGaussianSum 2 m : ℝ) - Real.log (binaryGaussianSum m : ℝ) -
      (m + 1) * Real.log 2| ≤ |KG| * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    refine (hG m hmG).trans ?_
    exact div_le_mul_rpow_neg_quarter hn0 (rpow_quarter_le_half_succ n)
  have a1 := abs_le.mp hP2
  have a2 := abs_le.mp hP0
  have a3 := abs_le.mp hGm
  rw [abs_le]
  constructor <;> linarith

end SymmetricSubgroupAsymptotics.OrderMoments
