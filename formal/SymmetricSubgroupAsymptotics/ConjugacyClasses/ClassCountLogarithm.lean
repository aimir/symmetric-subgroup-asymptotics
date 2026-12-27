module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassCoefficientSeries
public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedBenchmark
public import SymmetricSubgroupAsymptotics.GroupTheory.SubgroupConjugacyClassCount

@[expose] public section

/-!
# The logarithm of the number of conjugacy classes of subgroups

With `n = 2m` or `n = 2m + 1`, the number `s̃_n` of conjugacy classes of subgroups of `S_n` is
`(1 + O(2^{-cm})) g_m c̃_m` or `(1 + O(2^{-cm})) g_m (c̃_m + c̃_{m-1})`. This gives
`log₂ s̃_n ≤ n²/16 - (1/8) n log₂ n + O(n)`
(`logb_subgroupConjClassCount_le_of_asymptotic`).

Two bounds go in. The Gaussian sum satisfies `g_m ≤ (m + 1) φ⁻¹ 2^{m²/4}`
(`log_binaryGaussianSum_le`). The class coefficients satisfy the Cauchy bound
`c̃_k x^k ≤ exp(x + 7x²/6 + x⁴/12)` for `x ≥ 0` (`classCoefficient_mul_pow_le_exp`), and at
`x = n^{1/4}` this gives `ln c̃_k ≤ 9n/4 - (k/4) ln n` for `n ≥ 1`
(`log_classCoefficient_add_le`).
-/

set_option autoImplicit false
noncomputable section

namespace SymmetricSubgroupAsymptotics

/-- The Cauchy bound for the class coefficients: `c̃_k x^k ≤ exp(x + 7x²/6 + x⁴/12)` for
`x ≥ 0`. -/
theorem classCoefficient_mul_pow_le_exp (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    classCoefficient k * x ^ k ≤ Real.exp (x + 7 / 6 * x ^ 2 + 1 / 12 * x ^ 4) := by
  have h := classCoefficient_complex_hasSum (x : ℂ)
  have hr : HasSum (fun R : ℕ ↦ classCoefficient R * x ^ R)
      (Real.exp (x + 7 / 6 * x ^ 2 + 1 / 12 * x ^ 4)) := by
    rw [← Complex.hasSum_ofReal]
    push_cast
    exact h
  exact le_hasSum hr k fun j _ ↦ mul_nonneg (classCoefficient_pos j).le (pow_nonneg hx j)

/-- At `x = n^{1/4}`: `ln c̃_k + (k/4) ln n ≤ 9n/4` for `n ≥ 1`. -/
theorem log_classCoefficient_add_le (n k : ℕ) (hn : 1 ≤ n) :
    Real.log (classCoefficient k) + k / 4 * Real.log n ≤ 9 / 4 * n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (n : ℝ) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by
    rw [hx]
    exact Real.one_le_rpow hn' (by norm_num)
  have hxpos : 0 < x := by linarith
  have hx4 : x ^ 4 = n := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hlogx : Real.log x = 1 / 4 * Real.log n := by
    rw [hx, Real.log_rpow (by linarith)]
  have hc := classCoefficient_pos k
  have h := classCoefficient_mul_pow_le_exp k hxpos.le
  have hlog := Real.log_le_log (mul_pos hc (pow_pos hxpos k)) h
  rw [Real.log_exp, Real.log_mul hc.ne' (pow_pos hxpos k).ne', Real.log_pow, hlogx] at hlog
  have h1 : x ≤ x ^ 4 := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
  have h2 : x ^ 2 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
  rw [hx4] at h1 h2
  have hk : (k : ℝ) * (1 / 4 * Real.log n) = k / 4 * Real.log n := by ring
  linarith

/-- If `1 ≤ n ≤ 2k + 3`, then `ln c̃_k ≤ 9n/4 + (3/8) ln n - (n/8) ln n`. -/
theorem log_classCoefficient_le (n k : ℕ) (hn : 1 ≤ n) (hk : n ≤ 2 * k + 3) :
    Real.log (classCoefficient k) ≤ 9 / 4 * n + 3 / 8 * Real.log n - n / 8 * Real.log n := by
  have h := log_classCoefficient_add_le n k hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hk' : (n : ℝ) ≤ 2 * k + 3 := by exact_mod_cast hk
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hk') hlog]

/-- `ln g_m ≤ ln (m + 1) - ln φ + (m²/4) ln 2`. -/
theorem log_binaryGaussianSum_le (m : ℕ) :
    Real.log (binaryGaussianSum m) ≤
      Real.log (m + 1) - Real.log eulerProduct + (m : ℝ) ^ 2 / 4 * Real.log 2 := by
  have h := OrderMoments.weightedGaussianSum_upper 0 m
  rw [OrderMoments.weightedGaussianSum_zero] at h
  simp only [Nat.cast_zero, add_zero] at h
  have hg : (0 : ℝ) < binaryGaussianSum m := by exact_mod_cast binaryGaussianSum_pos m
  have hφ := euler_positive
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hlog := Real.log_le_log hg h
  rw [Real.log_mul (mul_pos hm (inv_pos.mpr hφ)).ne' (by positivity),
    Real.log_mul hm.ne' (inv_pos.mpr hφ).ne', Real.log_inv, Real.log_rpow two_pos] at hlog
  linarith

private theorem le_of_abs_div_sub_one_le {q D ε A : ℝ} (hD : 0 < D) (h : |q / D - 1| ≤ ε)
    (hε : ε ≤ A) : q ≤ (1 + A) * D := by
  have h1 := (abs_le.mp h).2
  have h2 : q / D ≤ 1 + A := by linarith
  rwa [div_le_iff₀ hD] at h2

/-- The class count asymptotic gives `log₂ s̃_n ≤ n²/16 - (1/8) n log₂ n + O(n)`. -/
theorem logb_subgroupConjClassCount_le_of_asymptotic
    (h : ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ m, N₀ ≤ m →
      |(subgroupConjClassCount (2 * m) : ℝ) /
            ((binaryGaussianSum m : ℝ) * classCoefficient m) - 1| ≤
          A * (2 : ℝ) ^ (-c * (m : ℝ)) ∧
        |(subgroupConjClassCount (2 * m + 1) : ℝ) /
            ((binaryGaussianSum m : ℝ) * (classCoefficient m + classCoefficient (m - 1))) - 1| ≤
          A * (2 : ℝ) ^ (-c * (m : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Real.logb 2 (subgroupConjClassCount n) ≤
        (n : ℝ) ^ 2 / 16 - 1 / 8 * (n : ℝ) * Real.logb 2 n + C * n := by
  obtain ⟨c, A, hc, hA, N₀, hN⟩ := h
  have hφ := euler_positive
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA1 : (0 : ℝ) < 1 + A := by linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = |Real.log (2 * (1 + A) / eulerProduct)| := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact abs_nonneg _
  refine ⟨(L + 4) / Real.log 2, div_pos (by linarith) hlog2, 2 * N₀ + 2, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hnpos : 0 < (n : ℝ) := by linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 9 / 4 * n + 3 / 8 * Real.log n - n / 8 * Real.log n :=
    ⟨_, rfl⟩
  have hcoef : ∀ k : ℕ, n ≤ 2 * k + 3 → classCoefficient k ≤ Real.exp E := fun k hk ↦
    (Real.log_le_iff_le_exp (classCoefficient_pos k)).mp
      (by rw [hE]; exact log_classCoefficient_le n k (by omega) hk)
  have hexp : 0 < Real.exp E := Real.exp_pos E
  have hratio : ∀ m : ℕ, A * (2 : ℝ) ^ (-c * (m : ℝ)) ≤ A := fun m ↦ by
    apply mul_le_of_le_one_right hA.le
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  -- The class count in each parity.
  have hcount : ∃ m : ℕ, 2 * m ≤ n ∧
      (subgroupConjClassCount n : ℝ) ≤
        (1 + A) * ((binaryGaussianSum m : ℝ) * (2 * Real.exp E)) := by
    rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
    · have hm0 : N₀ ≤ m := by omega
      have hg : (0 : ℝ) < binaryGaussianSum m := by exact_mod_cast binaryGaussianSum_pos m
      have hD : 0 < (binaryGaussianSum m : ℝ) * classCoefficient m :=
        mul_pos hg (classCoefficient_pos m)
      have h1 := le_of_abs_div_sub_one_le hD (hN m hm0).1 (hratio m)
      refine ⟨m, by omega, ?_⟩
      rw [hm]
      refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hg.le) hA1.le)
      have := hcoef m (by omega)
      linarith
    · have hm0 : N₀ ≤ m := by omega
      have hg : (0 : ℝ) < binaryGaussianSum m := by exact_mod_cast binaryGaussianSum_pos m
      have hD : 0 < (binaryGaussianSum m : ℝ) *
          (classCoefficient m + classCoefficient (m - 1)) :=
        mul_pos hg (add_pos (classCoefficient_pos m) (classCoefficient_pos (m - 1)))
      have h1 := le_of_abs_div_sub_one_le hD (hN m hm0).2 (hratio m)
      refine ⟨m, by omega, ?_⟩
      rw [hm]
      refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hg.le) hA1.le)
      have h2 := hcoef m (by omega)
      have h3 := hcoef (m - 1) (by omega)
      linarith
  obtain ⟨m, hmn, hle⟩ := hcount
  -- Take logarithms.
  have hcpos : (0 : ℝ) < subgroupConjClassCount n := by
    exact_mod_cast subgroupConjClassCount_pos n
  have hg : (0 : ℝ) < binaryGaussianSum m := by exact_mod_cast binaryGaussianSum_pos m
  have hlogc := Real.log_le_log hcpos hle
  rw [Real.log_mul hA1.ne' (mul_pos hg (by positivity)).ne', Real.log_mul hg.ne' (by positivity),
    Real.log_mul (by norm_num) hexp.ne', Real.log_exp] at hlogc
  have hgl := log_binaryGaussianSum_le m
  have hK : Real.log (2 * (1 + A) / eulerProduct) =
      Real.log 2 + Real.log (1 + A) - Real.log eulerProduct := by
    rw [Real.log_div (mul_pos two_pos hA1).ne' hφ.ne', Real.log_mul (by norm_num) hA1.ne']
  have hKL : Real.log (2 * (1 + A) / eulerProduct) ≤ L := by
    rw [hL]
    exact le_abs_self _
  have hLn : L ≤ L * n := le_mul_of_one_le_right hL0 hn1
  have hm1 : Real.log ((m : ℝ) + 1) ≤ m := by
    have := Real.log_le_sub_one_of_pos (x := (m : ℝ) + 1) (by positivity)
    linarith
  have hmn' : (2 : ℝ) * m ≤ n := by exact_mod_cast hmn
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hsq : (m : ℝ) ^ 2 / 4 * Real.log 2 ≤ (n : ℝ) ^ 2 / 16 * Real.log 2 := by
    apply mul_le_mul_of_nonneg_right _ hlog2.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hmn') (add_nonneg hnpos.le (mul_nonneg zero_le_two hm0))]
  have hlogn : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos hnpos
    linarith
  have key : Real.log (subgroupConjClassCount n) ≤
      (n : ℝ) ^ 2 / 16 * Real.log 2 - (n : ℝ) / 8 * Real.log n + (L + 4) * n := by
    linarith
  have hl2 : Real.log 2 ≠ 0 := hlog2.ne'
  have hrhs : (n : ℝ) ^ 2 / 16 - 1 / 8 * (n : ℝ) * Real.logb 2 n + (L + 4) / Real.log 2 * n =
      ((n : ℝ) ^ 2 / 16 * Real.log 2 - (n : ℝ) / 8 * Real.log n + (L + 4) * n) /
        Real.log 2 := by
    unfold Real.logb
    field_simp
  rw [hrhs]
  unfold Real.logb
  exact div_le_div_of_nonneg_right key hlog2.le

end SymmetricSubgroupAsymptotics
