module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassCoefficientSeries

@[expose] public section

/-!
# The class benchmark

The sum of `|N(G)| |G|^s / n!` over the subgroups `G` of `S_n` is compared with
`B̃_s(n) = G_m(s) (C̃_m(s) + η 3^s C̃_{m-1}(s))`, where `m = ⌊n/2⌋`, `η = n mod 2`,
`G_m(s) = ∑_j [m choose j]_2 2^{sj}` (`weightedGaussianSum`), and `C̃_j(s)` is the coefficient of
`x^j` in `exp(x + (1/6 + 2^s) x² + 2^s x⁴/12)` (`classCriticalCoefficient`).

The polynomial is that of the order-weighted benchmark, `x/2 + (1/24 + 2^s/8) x² + 2^s x⁴/384`,
with the term of each critical action `K` multiplied by `|K|`, and the `S_3` term loses its factor
`1/6` in the same way. At `s = 0` the coefficient is `c̃_j` (`classCriticalCoefficient_zero`), so
`B̃_0(2m) = g_m c̃_m` and `B̃_0(2m+1) = g_m (c̃_m + c̃_{m-1})` for `m ≥ 1`, the main terms of
Appendix D (`classBenchmark_zero_even`, `classBenchmark_zero_odd`).

The file also proves the backward shift of `C̃_j(s)` and the ratio of two benchmarks, which the
class kernels use.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SymmetricSubgroupAsymptotics

open OrderMoments

/-! ### The class coefficient -/

/-- The coefficient `C̃_r(s)` of `x^r` in `exp(x + (1/6 + 2^s) x² + 2^s x⁴/12)`. -/
def classCriticalCoefficient (s r : ℕ) : ℚ :=
  quarticCoefficient 1 (1 / 6 + 2 ^ s) (2 ^ s / 12) r

theorem classCriticalCoefficient_nonneg (s r : ℕ) : 0 ≤ classCriticalCoefficient s r :=
  quarticCoefficient_nonneg (by norm_num) (by positivity) (by positivity) r

theorem classCriticalCoefficient_pos (s r : ℕ) : 0 < classCriticalCoefficient s r :=
  (by positivity : (0 : ℚ) < 1 ^ r / r.factorial).trans_le
    (quarticCoefficient_ge (by norm_num) (by positivity) (by positivity) r)

/-- At `s = 0` the polynomial is `x + 7x²/6 + x⁴/12`, whose coefficients are the `c̃_r`. -/
theorem classCriticalCoefficient_zero (r : ℕ) :
    (classCriticalCoefficient 0 r : ℝ) = classCoefficient r := by
  rw [classCoefficient_eq_quarticCoefficient]
  unfold classCriticalCoefficient
  have h1 : (1 / 6 + 2 ^ 0 : ℚ) = 7 / 6 := by norm_num
  have h2 : ((2 : ℚ) ^ 0 / 12) = 1 / 12 := by norm_num
  rw [h1, h2]

/-- Moving `h` steps back costs at most `(r + h)^h`. -/
theorem classCriticalCoefficient_shift_le (s r h : ℕ) :
    classCriticalCoefficient s r ≤
      ((r + h : ℕ) : ℚ) ^ h * classCriticalCoefficient s (r + h) := by
  have hs := quarticCoefficient_shift_le (α := 1) (β := 1 / 6 + 2 ^ s) (γ := 2 ^ s / 12)
    (by norm_num) (by positivity) (by positivity) r h
  rw [one_pow, one_mul] at hs
  exact hs

/-! ### The class benchmark -/

/-- `C̃_r(s) + ε 3^s C̃_{r-1}(s)`, with the shifted term absent at rank zero. -/
def classParityCoefficient (s ε r : ℕ) : ℚ :=
  classCriticalCoefficient s r +
    if ε = 1 ∧ 0 < r then 3 ^ s * classCriticalCoefficient s (r - 1) else 0

theorem critical_le_classParity (s ε r : ℕ) :
    classCriticalCoefficient s r ≤ classParityCoefficient s ε r := by
  unfold classParityCoefficient
  apply le_add_of_nonneg_right
  split_ifs
  · exact mul_nonneg (by positivity) (classCriticalCoefficient_nonneg _ _)
  · exact le_rfl

theorem classParityCoefficient_pos (s ε r : ℕ) : 0 < classParityCoefficient s ε r :=
  (classCriticalCoefficient_pos s r).trans_le (critical_le_classParity s ε r)

/-- `B̃_s(n) = G_m(s) (C̃_m(s) + η 3^s C̃_{m-1}(s))`. -/
def classBenchmark (s n : ℕ) : ℝ :=
  (weightedGaussianSum s (halfDegree n) : ℝ) *
    (classParityCoefficient s (parity n) (halfDegree n) : ℝ)

theorem classBenchmark_pos (s n : ℕ) : 0 < classBenchmark s n := by
  unfold classBenchmark
  have hG : (0 : ℝ) < weightedGaussianSum s (halfDegree n) := by
    exact_mod_cast weightedGaussianSum_pos s _
  have hC : (0 : ℝ) < classParityCoefficient s (parity n) (halfDegree n) := by
    exact_mod_cast classParityCoefficient_pos s _ _
  positivity

theorem classBenchmark_zero_even (R : ℕ) :
    classBenchmark 0 (2 * R) = (binaryGaussianSum R : ℝ) * classCoefficient R := by
  have hm : halfDegree (2 * R) = R := by unfold halfDegree; omega
  have hp : parity (2 * R) = 0 := by unfold parity; omega
  unfold classBenchmark
  rw [hm, hp, weightedGaussianSum_zero, ← classCriticalCoefficient_zero]
  congr 1
  simp [classParityCoefficient]

theorem classBenchmark_zero_odd (R : ℕ) (hR : 0 < R) :
    classBenchmark 0 (2 * R + 1) =
      (binaryGaussianSum R : ℝ) * (classCoefficient R + classCoefficient (R - 1)) := by
  have hm : halfDegree (2 * R + 1) = R := by unfold halfDegree; omega
  have hp : parity (2 * R + 1) = 1 := by unfold parity; omega
  unfold classBenchmark
  rw [hm, hp, weightedGaussianSum_zero, ← classCriticalCoefficient_zero,
    ← classCriticalCoefficient_zero]
  congr 1
  simp [classParityCoefficient, hR]

/-- The ratio of a coefficient to a later parity coefficient. -/
theorem classCoefficient_ratio_le (s ε M h : ℕ) :
    (classCriticalCoefficient s M : ℝ) / (classParityCoefficient s ε (M + h) : ℝ) ≤
      ((M + h : ℕ) : ℝ) ^ h := by
  have hr : classCriticalCoefficient s M / classParityCoefficient s ε (M + h) ≤
      ((M + h : ℕ) : ℚ) ^ h := by
    apply (div_le_iff₀ (classParityCoefficient_pos _ _ _)).mpr
    exact (classCriticalCoefficient_shift_le s M h).trans
      (mul_le_mul_of_nonneg_left (critical_le_classParity s ε (M + h)) (by positivity))
  exact_mod_cast hr

/-- The ratio of an even benchmark to an arbitrary one. -/
theorem classBenchmark_ratio (s N ε M : ℕ) (hε : ε ≤ 1) :
    classBenchmark s (2 * M) / classBenchmark s (2 * N + ε) =
      ((classCriticalCoefficient s M : ℝ) / (classParityCoefficient s ε N : ℝ)) *
        ((weightedGaussianSum s M : ℝ) / (weightedGaussianSum s N : ℝ)) := by
  have hm : halfDegree (2 * M) = M := by unfold halfDegree; omega
  have hn : halfDegree (2 * N + ε) = N := by unfold halfDegree; omega
  have hpm : parity (2 * M) = 0 := by unfold parity; omega
  have hpn : parity (2 * N + ε) = ε := by unfold parity; omega
  unfold classBenchmark
  rw [hm, hn, hpm, hpn]
  have hzero : classParityCoefficient s 0 M = classCriticalCoefficient s M := by
    simp [classParityCoefficient]
  rw [hzero]
  have hG : (weightedGaussianSum s N : ℝ) ≠ 0 := by
    exact_mod_cast (weightedGaussianSum_pos s N).ne'
  have hP : (classParityCoefficient s ε N : ℝ) ≠ 0 := by
    exact_mod_cast (classParityCoefficient_pos s ε N).ne'
  field_simp

end SymmetricSubgroupAsymptotics

end
