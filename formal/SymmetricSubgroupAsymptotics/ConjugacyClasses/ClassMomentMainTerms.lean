module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassBenchmark
public import SymmetricSubgroupAsymptotics.OrderMoments.OrderMomentMainTerms

@[expose] public section

/-!
# The ratios `B̃_1(n)/B̃_0(n)` and `B̃_2(n)/B̃_0(n)`

Scaling `x` by `2` turns `exp(x/2 + (1/24 + 2^{s+1}/8)x² + 2^{s+1}x⁴/384)` into
`exp(x + (1/6 + 2^s)x² + 2^s x⁴/12)`, so the class coefficient of weight `s` is the order
coefficient of weight `s + 1` times `2^r` (`classParityCoefficient_eq`). The expansions of the
order coefficients (`weightedParityCoefficient_log_expansion`) and of the Gaussian sums
(`log_weightedGaussianSum_one`, `log_weightedGaussianSum_two`) then give, for `n = 2m + ε` with
`ε ∈ {0, 1}`, `log(B̃_1(n)/B̃_0(n)) = classMeanLogMain ε m + O(n^{-1/4})` and
`log(B̃_2(n)/B̃_0(n)) = classVarianceLogMain ε m + O(n^{-1/4})`
(`log_classBenchmark_ratio_one`, `log_classBenchmark_ratio_two`). With
`θ_z = ∑_u 2^{-(u+z)²}`,
* `classMeanLogMain ε m = (-1)^m log(θ_{1/2}/θ_0) + ((3m+1)/4) log 2 +
  (13/(6√2) - 7/6)√(3m) + (2^{-1/4} - 1)(3m)^{1/4} - 71/48 + ε log(3·2^{-1/4})`,
* `classVarianceLogMain ε m = ((3m+2)/2) log 2 + (11/12)√(3m) + (2^{-1/2} - 1)(3m)^{1/4} - 143/32 +
  ε log(9·2^{-1/2})`.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Filter

namespace SymmetricSubgroupAsymptotics

open OrderMoments

/-! ### The class coefficients as order coefficients -/

/-- Scaling `x` by `l` multiplies the coefficient of `x^r` by `l^r`. -/
theorem quarticCoefficient_scale (l α β γ : ℚ) (r : ℕ) :
    quarticCoefficient (l * α) (l ^ 2 * β) (l ^ 4 * γ) r = l ^ r * quarticCoefficient α β γ r := by
  unfold quarticCoefficient
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  unfold quarticSummand
  split_ifs with h
  · unfold quarticTerm
    rw [← h]
    ring
  · rw [mul_zero]

/-- `C̃_r(s) = 2^r C_r(s + 1)`. -/
theorem classCriticalCoefficient_eq (s r : ℕ) :
    classCriticalCoefficient s r = 2 ^ r * weightedCriticalCoefficient (s + 1) r := by
  unfold classCriticalCoefficient weightedCriticalCoefficient
  rw [← quarticCoefficient_scale]
  congr 1 <;> ring

/-- `C̃_r(s) + ε 3^s C̃_{r-1}(s) = 2^r (C_r(s+1) + ε κ_{s+1} C_{r-1}(s+1))`. -/
theorem classParityCoefficient_eq (s ε r : ℕ) :
    classParityCoefficient s ε r = 2 ^ r * weightedParityCoefficient (s + 1) ε r := by
  unfold classParityCoefficient weightedParityCoefficient
  rw [classCriticalCoefficient_eq, mul_add]
  congr 1
  split_ifs with h
  · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [classCriticalCoefficient_eq, Nat.add_sub_cancel]
    ring
  · rw [mul_zero]

/-! ### The main terms -/

/-- The logarithm of the main term of the mean of `|G|` over the classes. -/
def classMeanLogMain (ε m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * Real.log (binaryTheta (1 / 2) / binaryTheta 0) +
    (3 * (m : ℝ) + 1) / 4 * Real.log 2 +
    (13 / (6 * Real.sqrt 2) - 7 / 6) * Real.sqrt (3 * (m : ℝ)) +
    ((2 : ℝ) ^ (-(1 / 4 : ℝ)) - 1) * (3 * (m : ℝ)) ^ (1 / 4 : ℝ) - 71 / 48 +
    ε * Real.log (3 * (2 : ℝ) ^ (-(1 / 4 : ℝ)))

/-- The logarithm of the main term of the variance of `|G|` over the classes. -/
def classVarianceLogMain (ε m : ℕ) : ℝ :=
  (3 * (m : ℝ) + 2) / 2 * Real.log 2 + 11 / 12 * Real.sqrt (3 * (m : ℝ)) +
    ((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1) * (3 * (m : ℝ)) ^ (1 / 4 : ℝ) - 143 / 32 +
    ε * Real.log (9 * (2 : ℝ) ^ (-(1 / 2 : ℝ)))

theorem three_rpow_quarter_sq (m : ℕ) :
    ((3 * (m : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (3 * (m : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  norm_num

theorem rpow_quarter_eq_mul {X c Y : ℝ} (hc : 0 ≤ c) (hY : 0 ≤ Y) (h : X = c ^ 4 * Y) :
    X ^ (1 / 4 : ℝ) = c * Y ^ (1 / 4 : ℝ) := by
  rw [h, Real.mul_rpow (by positivity) hY, ← Real.rpow_natCast, ← Real.rpow_mul hc]
  norm_num

theorem classScale_one (m : ℕ) :
    weightedScale 1 m = 2 * (3 * (m : ℝ)) ^ (1 / 4 : ℝ) := by
  unfold weightedScale weightedQuartic
  exact rpow_quarter_eq_mul (by norm_num) (by positivity) (by ring)

theorem two_rpow_neg_quarter_pow_four : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 = 1 / 2 := by
  have hs2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  rw [show 4 = 2 * 2 from rfl, pow_mul, two_rpow_neg_quarter_sq, hs2]

theorem two_rpow_neg_half_pow_four : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 4 = 1 / 4 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, two_rpow_neg_half_sq]
  norm_num

theorem classScale_two (m : ℕ) :
    weightedScale 2 m = 2 * (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (3 * (m : ℝ)) ^ (1 / 4 : ℝ) := by
  unfold weightedScale weightedQuartic
  refine rpow_quarter_eq_mul (by positivity) (by positivity) ?_
  linear_combination (-(48 : ℝ) * m) * two_rpow_neg_quarter_pow_four

theorem classScale_three (m : ℕ) :
    weightedScale 3 m = 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 * (m : ℝ)) ^ (1 / 4 : ℝ) := by
  unfold weightedScale weightedQuartic
  refine rpow_quarter_eq_mul (by positivity) (by positivity) ?_
  linear_combination (-(48 : ℝ) * m) * two_rpow_neg_half_pow_four

/-- `log(G_m(1)/G_m(0)) + log(P_{2,ε,m}/P_{1,ε,m})` has main term `classMeanLogMain ε m`. -/
theorem classLogMain_one_sub (ε m : ℕ) (hm : 0 < m) :
    weightedLogMain 2 ε m - weightedLogMain 1 ε m + gaussianOneMain m = classMeanLogMain ε m := by
  have hq : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  have hw : (0 : ℝ) < (3 * (m : ℝ)) ^ (1 / 4 : ℝ) := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hq2 := two_rpow_neg_quarter_sq
  have hw2 := three_rpow_quarter_sq m
  have hlogq : Real.log ((2 : ℝ) ^ (-(1 / 4 : ℝ))) = -(1 / 4) * Real.log 2 :=
    Real.log_rpow (by norm_num) _
  have hlog3q : Real.log (3 * (2 : ℝ) ^ (-(1 / 4 : ℝ))) =
      Real.log 3 + Real.log ((2 : ℝ) ^ (-(1 / 4 : ℝ))) :=
    Real.log_mul (by norm_num) hq.ne'
  have hA2 : Real.log (weightedShift 2 * weightedScale 2 m) =
      Real.log 3 + Real.log ((2 : ℝ) ^ (-(1 / 4 : ℝ))) +
        Real.log ((3 * (m : ℝ)) ^ (1 / 4 : ℝ)) := by
    rw [classScale_two, show weightedShift 2 *
        (2 * (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (3 * (m : ℝ)) ^ (1 / 4 : ℝ)) =
        3 * (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (3 * (m : ℝ)) ^ (1 / 4 : ℝ) by
          unfold weightedShift
          ring,
      Real.log_mul (by positivity) hw.ne', Real.log_mul (by norm_num) hq.ne']
  have hA1 : Real.log (weightedShift 1 * weightedScale 1 m) =
      Real.log ((3 * (m : ℝ)) ^ (1 / 4 : ℝ)) := by
    rw [classScale_one, show weightedShift 1 * (2 * (3 * (m : ℝ)) ^ (1 / 4 : ℝ)) =
        (3 * (m : ℝ)) ^ (1 / 4 : ℝ) by
          unfold weightedShift
          ring]
  have hL2 : Real.log (weightedScale 2 m) =
      Real.log 2 + Real.log ((2 : ℝ) ^ (-(1 / 4 : ℝ))) +
        Real.log ((3 * (m : ℝ)) ^ (1 / 4 : ℝ)) := by
    rw [classScale_two, Real.log_mul (by positivity) hw.ne', Real.log_mul (by norm_num) hq.ne']
  have hL1 : Real.log (weightedScale 1 m) =
      Real.log 2 + Real.log ((3 * (m : ℝ)) ^ (1 / 4 : ℝ)) := by
    rw [classScale_one, Real.log_mul (by norm_num) hw.ne']
  have hb2 : weightedQuadratic 2 = 13 / 24 := by norm_num [weightedQuadratic]
  have hb1 : weightedQuadratic 1 = 7 / 24 := by norm_num [weightedQuadratic]
  have hc2 : weightedQuartic 2 = 1 / 96 := by norm_num [weightedQuartic]
  have hc1 : weightedQuartic 1 = 1 / 192 := by norm_num [weightedQuartic]
  unfold weightedLogMain gaussianOneMain classMeanLogMain
  rw [hA2, hA1, hL2, hL1, classScale_two, classScale_one, hb2, hb1, hc2, hc1, hlog3q]
  linear_combination (13 / 6 * ((3 * (m : ℝ)) ^ (1 / 4 : ℝ)) ^ 2) * hq2 +
    (13 / 6 * (Real.sqrt 2)⁻¹ - 7 / 6) * hw2 - (m : ℝ) * hlogq

/-- `log(G_m(2)/G_m(0)) + log(P_{3,ε,m}/P_{1,ε,m})` has main term `classVarianceLogMain ε m`. -/
theorem classLogMain_two_sub (ε m : ℕ) (hm : 0 < m) :
    weightedLogMain 3 ε m - weightedLogMain 1 ε m + (m + 1) * Real.log 2 =
      classVarianceLogMain ε m := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hw : (0 : ℝ) < (3 * (m : ℝ)) ^ (1 / 4 : ℝ) := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hp2 := two_rpow_neg_half_sq
  have hw2 := three_rpow_quarter_sq m
  have hlogp : Real.log ((2 : ℝ) ^ (-(1 / 2 : ℝ))) = -(1 / 2) * Real.log 2 :=
    Real.log_rpow (by norm_num) _
  have hlog9p : Real.log (9 * (2 : ℝ) ^ (-(1 / 2 : ℝ))) =
      Real.log 9 + Real.log ((2 : ℝ) ^ (-(1 / 2 : ℝ))) :=
    Real.log_mul (by norm_num) hp.ne'
  have hA3 : Real.log (weightedShift 3 * weightedScale 3 m) =
      Real.log 9 + Real.log ((2 : ℝ) ^ (-(1 / 2 : ℝ))) +
        Real.log ((3 * (m : ℝ)) ^ (1 / 4 : ℝ)) := by
    rw [classScale_three, show weightedShift 3 *
        (2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 * (m : ℝ)) ^ (1 / 4 : ℝ)) =
        9 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 * (m : ℝ)) ^ (1 / 4 : ℝ) by
          unfold weightedShift
          ring,
      Real.log_mul (by positivity) hw.ne', Real.log_mul (by norm_num) hp.ne']
  have hA1 : Real.log (weightedShift 1 * weightedScale 1 m) =
      Real.log ((3 * (m : ℝ)) ^ (1 / 4 : ℝ)) := by
    rw [classScale_one, show weightedShift 1 * (2 * (3 * (m : ℝ)) ^ (1 / 4 : ℝ)) =
        (3 * (m : ℝ)) ^ (1 / 4 : ℝ) by
          unfold weightedShift
          ring]
  have hL3 : Real.log (weightedScale 3 m) =
      Real.log 2 + Real.log ((2 : ℝ) ^ (-(1 / 2 : ℝ))) +
        Real.log ((3 * (m : ℝ)) ^ (1 / 4 : ℝ)) := by
    rw [classScale_three, Real.log_mul (by positivity) hw.ne', Real.log_mul (by norm_num) hp.ne']
  have hL1 : Real.log (weightedScale 1 m) =
      Real.log 2 + Real.log ((3 * (m : ℝ)) ^ (1 / 4 : ℝ)) := by
    rw [classScale_one, Real.log_mul (by norm_num) hw.ne']
  have hb3 : weightedQuadratic 3 = 25 / 24 := by norm_num [weightedQuadratic]
  have hb1 : weightedQuadratic 1 = 7 / 24 := by norm_num [weightedQuadratic]
  have hc3 : weightedQuartic 3 = 1 / 48 := by norm_num [weightedQuartic]
  have hc1 : weightedQuartic 1 = 1 / 192 := by norm_num [weightedQuartic]
  unfold weightedLogMain classVarianceLogMain
  rw [hA3, hA1, hL3, hL1, classScale_three, classScale_one, hb3, hb1, hc3, hc1, hlog9p]
  linear_combination (25 / 6 * ((3 * (m : ℝ)) ^ (1 / 4 : ℝ)) ^ 2) * hp2 +
    (25 / 12 - 7 / 6) * hw2 - (m : ℝ) * hlogp

/-! ### The error terms -/

/-- `n^{1/4} ≤ L_s(⌊n/2⌋)` for `s ≤ 3` and `n ≥ 2`. -/
theorem rpow_quarter_le_weightedScale_of_le_three {s n : ℕ} (hs : s ≤ 3) (hn : 2 ≤ n) :
    (n : ℝ) ^ (1 / 4 : ℝ) ≤ weightedScale s (n / 2) := by
  unfold weightedScale weightedQuartic
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  have h2s : (2 : ℝ) ^ s ≤ 8 := by
    calc (2 : ℝ) ^ s ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hs
      _ = 8 := by norm_num
  have hm : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
    have : n ≤ 3 * (n / 2) := by omega
    exact_mod_cast this
  rw [le_div_iff₀ (by positivity)]
  have hm0 : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2s (Nat.cast_nonneg (α := ℝ) n)]

theorem log_classBenchmark_div (s n : ℕ) :
    Real.log (classBenchmark s n / classBenchmark 0 n) =
      Real.log (weightedGaussianSum s (n / 2) : ℝ) -
        Real.log (binaryGaussianSum (n / 2) : ℝ) +
        (Real.log (weightedParityCoefficient (s + 1) (n % 2) (n / 2) : ℝ) -
          Real.log (weightedParityCoefficient 1 (n % 2) (n / 2) : ℝ)) := by
  have hG : (0 : ℝ) < weightedGaussianSum s (n / 2) := by
    exact_mod_cast weightedGaussianSum_pos _ _
  have hg : (0 : ℝ) < binaryGaussianSum (n / 2) := by exact_mod_cast binaryGaussianSum_pos _
  have hP : (0 : ℝ) < weightedParityCoefficient (s + 1) (n % 2) (n / 2) := by
    exact_mod_cast weightedParityCoefficient_pos _ _ _
  have hP0 : (0 : ℝ) < weightedParityCoefficient 1 (n % 2) (n / 2) := by
    exact_mod_cast weightedParityCoefficient_pos _ _ _
  have h2 : (2 : ℝ) ^ (n / 2) ≠ 0 := by positivity
  have hc : ∀ t : ℕ, (classParityCoefficient t (n % 2) (n / 2) : ℝ) =
      2 ^ (n / 2) * (weightedParityCoefficient (t + 1) (n % 2) (n / 2) : ℝ) := by
    intro t
    rw [classParityCoefficient_eq]
    push_cast
    ring
  have hratio : classBenchmark s n / classBenchmark 0 n =
      ((weightedGaussianSum s (n / 2) : ℝ) / binaryGaussianSum (n / 2)) *
        ((weightedParityCoefficient (s + 1) (n % 2) (n / 2) : ℝ) /
          weightedParityCoefficient 1 (n % 2) (n / 2)) := by
    unfold classBenchmark halfDegree parity
    rw [hc s, hc 0, weightedGaussianSum_zero, mul_div_mul_comm, mul_div_mul_left _ _ h2]
  rw [hratio, Real.log_mul (div_pos hG hg).ne' (div_pos hP hP0).ne', Real.log_div hG.ne' hg.ne',
    Real.log_div hP.ne' hP0.ne']

/-- `log(B̃_1(n)/B̃_0(n)) = classMeanLogMain (n mod 2) ⌊n/2⌋ + O(n^{-1/4})`. -/
theorem log_classBenchmark_ratio_one :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |Real.log (classBenchmark 1 n / classBenchmark 0 n) -
          classMeanLogMain (n % 2) (n / 2)| ≤ K * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨KG, NG, hG⟩ := log_weightedGaussianSum_one
  obtain ⟨K20, N20, h20⟩ := weightedParityCoefficient_log_expansion 2 0 (by norm_num)
  obtain ⟨K21, N21, h21⟩ := weightedParityCoefficient_log_expansion 2 1 (by norm_num)
  obtain ⟨K10, N10, h10⟩ := weightedParityCoefficient_log_expansion 1 0 (by norm_num)
  obtain ⟨K11, N11, h11⟩ := weightedParityCoefficient_log_expansion 1 1 le_rfl
  refine ⟨|KG| + (|K20| + |K21|) + (|K10| + |K11|),
    2 * (NG + N20 + N21 + N10 + N11 + 1), ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hdiv := log_classBenchmark_div 1 n
  rw [show (1 : ℕ) + 1 = 2 from rfl] at hdiv
  rw [hdiv, ← classLogMain_one_sub (n % 2) (n / 2) (by omega)]
  set m := n / 2 with hmdef
  set ε := n % 2 with hεdef
  have hmG : NG ≤ m := by omega
  have hP2 : |Real.log (weightedParityCoefficient 2 ε m) - weightedLogMain 2 ε m| ≤
      (|K20| + |K21|) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hL := rpow_quarter_le_weightedScale_of_le_three (s := 2) (by norm_num) hn2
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
  have hP1 : |Real.log (weightedParityCoefficient 1 ε m) - weightedLogMain 1 ε m| ≤
      (|K10| + |K11|) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hL := rpow_quarter_le_weightedScale_of_le_three (s := 1) (by norm_num) hn2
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
  have hGm : |Real.log (weightedGaussianSum 1 m : ℝ) - Real.log (binaryGaussianSum m : ℝ) -
      gaussianOneMain m| ≤ |KG| * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    refine (hG m hmG).trans ?_
    exact div_le_mul_rpow_neg_quarter hn0 (rpow_quarter_le_half_succ n)
  have a1 := abs_le.mp hP2
  have a2 := abs_le.mp hP1
  have a3 := abs_le.mp hGm
  rw [abs_le]
  constructor <;> linarith

/-- `log(B̃_2(n)/B̃_0(n)) = classVarianceLogMain (n mod 2) ⌊n/2⌋ + O(n^{-1/4})`. -/
theorem log_classBenchmark_ratio_two :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |Real.log (classBenchmark 2 n / classBenchmark 0 n) -
          classVarianceLogMain (n % 2) (n / 2)| ≤ K * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨KG, NG, hG⟩ := log_weightedGaussianSum_two
  obtain ⟨K30, N30, h30⟩ := weightedParityCoefficient_log_expansion 3 0 (by norm_num)
  obtain ⟨K31, N31, h31⟩ := weightedParityCoefficient_log_expansion 3 1 (by norm_num)
  obtain ⟨K10, N10, h10⟩ := weightedParityCoefficient_log_expansion 1 0 (by norm_num)
  obtain ⟨K11, N11, h11⟩ := weightedParityCoefficient_log_expansion 1 1 le_rfl
  refine ⟨|KG| + (|K30| + |K31|) + (|K10| + |K11|),
    2 * (NG + N30 + N31 + N10 + N11 + 1), ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hdiv := log_classBenchmark_div 2 n
  rw [show (2 : ℕ) + 1 = 3 from rfl] at hdiv
  rw [hdiv, ← classLogMain_two_sub (n % 2) (n / 2) (by omega)]
  set m := n / 2 with hmdef
  set ε := n % 2 with hεdef
  have hmG : NG ≤ m := by omega
  have hP3 : |Real.log (weightedParityCoefficient 3 ε m) - weightedLogMain 3 ε m| ≤
      (|K30| + |K31|) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hL := rpow_quarter_le_weightedScale_of_le_three (s := 3) le_rfl hn2
    rcases Nat.lt_or_ge ε 1 with h | h
    · have hε0 : ε = 0 := by omega
      rw [hε0]
      refine (h30 m (by omega)).trans ((div_le_mul_rpow_neg_quarter hn0 hL).trans ?_)
      gcongr
      linarith [abs_nonneg K31]
    · have hε1 : ε = 1 := by omega
      rw [hε1]
      refine (h31 m (by omega)).trans ((div_le_mul_rpow_neg_quarter hn0 hL).trans ?_)
      gcongr
      linarith [abs_nonneg K30]
  have hP1 : |Real.log (weightedParityCoefficient 1 ε m) - weightedLogMain 1 ε m| ≤
      (|K10| + |K11|) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hL := rpow_quarter_le_weightedScale_of_le_three (s := 1) (by norm_num) hn2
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
  have hGm : |Real.log (weightedGaussianSum 2 m : ℝ) - Real.log (binaryGaussianSum m : ℝ) -
      (m + 1) * Real.log 2| ≤ |KG| * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    refine (hG m hmG).trans ?_
    exact div_le_mul_rpow_neg_quarter hn0 (rpow_quarter_le_half_succ n)
  have a1 := abs_le.mp hP3
  have a2 := abs_le.mp hP1
  have a3 := abs_le.mp hGm
  rw [abs_le]
  constructor <;> linarith

end SymmetricSubgroupAsymptotics
