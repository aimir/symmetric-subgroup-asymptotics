module

public import SymmetricSubgroupAsymptotics.Counting.CriticalProfileMoments
public import SymmetricSubgroupAsymptotics.Counting.ShiftedCoefficientRatio
public import SymmetricSubgroupAsymptotics.Analysis.SaddleEstimates
public import SymmetricSubgroupAsymptotics.Analysis.Saddle
public import SymmetricSubgroupAsymptotics.Analysis.Foundations

@[expose] public section

/-!
# The mean and variance of `d8 + e8` over the critical profiles

Weight each profile of rank `r` by its weight, so that the total weight is `c_r`. The number
`d8 + e8` of orbits with action `D₈` or `2^{1+4}_+` then has mean `kernelRankMean r` and variance
`kernelRankVariance r`. With `ξ = (96r)^{1/4}` (`saddleScale r`),

* `kernelRankMean r = r/4 + ξ²/24 - ξ/8 - 2/3 + O(1/ξ)` (`kernelRankMean_error`),
* `kernelRankVariance r = ξ²/24 + O(ξ)` (`kernelRankVariance_error`).

Both follow from the exact moments of `CriticalProfileMoments.lean` and the ratios
`c_{r-h}/c_r = ρ^h (1 + O(1/r))` for `h ≤ 4` (`criticalCoefficient_ratio_pow_error`), where `ρ`
is the saddle point. These ratios come from the adjacent ratio `c_{r-1}/c_r = ρ (1 + O(1/r))`
(`criticalCoefficient_shifted_ratio_absolute_error`) and `ρ_r - ρ_{r-j} = O(ρ_r/r)`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace SymmetricSubgroupAsymptotics

/-! ### The saddle point at nearby ranks -/

theorem saddleRadius_pow_four_ge (r : ℕ) (hr : 0 < r) : (r : ℝ) ≤ saddleRadius r ^ 4 := by
  have hρ := saddleRadius_pos r hr
  have hm := saddleMean_saddleRadius r hr
  unfold saddleMean at hm
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  by_cases h1 : saddleRadius r < 1
  · exfalso
    have h2 : saddleRadius r ^ 2 < 1 := pow_lt_one₀ hρ.le h1 (by norm_num)
    have h4 : saddleRadius r ^ 4 < 1 := pow_lt_one₀ hρ.le h1 (by norm_num)
    linarith
  · push Not at h1
    have h2 : saddleRadius r ≤ saddleRadius r ^ 4 := le_self_pow₀ h1 (by norm_num)
    have h3 : saddleRadius r ^ 2 ≤ saddleRadius r ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    linarith

/-- The saddle point grows slowly: `0 ≤ ρ_r - ρ_s ≤ 96 (r - s) ρ_r / r` for `0 < s ≤ r`. -/
theorem saddleRadius_sub_le {s r : ℕ} (hs : 0 < s) (hsr : s ≤ r) :
    0 ≤ saddleRadius r - saddleRadius s ∧
      saddleRadius r - saddleRadius s ≤ 96 * ((r : ℝ) - s) * saddleRadius r / r := by
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hyx : saddleRadius s ≤ saddleRadius r := by
    rcases eq_or_lt_of_le hsr with h | h
    · rw [h]
    · exact (saddleRadius_lt_saddleRadius hs h).le
  have hx := saddleRadius_pos r hr
  have hy := saddleRadius_pos s hs
  have hmx := saddleMean_saddleRadius r hr
  have hmy := saddleMean_saddleRadius s hs
  unfold saddleMean at hmx hmy
  have hx4 := saddleRadius_pow_four_ge r hr
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨by linarith, ?_⟩
  have h3 : saddleRadius s ^ 3 ≤ saddleRadius r ^ 3 := pow_le_pow_left₀ hy.le hyx 3
  have h2 : saddleRadius s ^ 2 ≤ saddleRadius r ^ 2 := pow_le_pow_left₀ hy.le hyx 2
  have h1 : (saddleRadius r - saddleRadius s) * saddleRadius r ^ 3 ≤
      saddleRadius r ^ 4 - saddleRadius s ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left h3 hy.le]
  have h4 : saddleRadius r ^ 4 - saddleRadius s ^ 4 ≤ 96 * ((r : ℝ) - s) := by linarith
  rw [le_div_iff₀ hrR]
  calc (saddleRadius r - saddleRadius s) * r
      ≤ (saddleRadius r - saddleRadius s) * saddleRadius r ^ 4 :=
        mul_le_mul_of_nonneg_left hx4 (by linarith)
    _ = ((saddleRadius r - saddleRadius s) * saddleRadius r ^ 3) * saddleRadius r := by ring
    _ ≤ (96 * ((r : ℝ) - s)) * saddleRadius r :=
        mul_le_mul_of_nonneg_right (h1.trans h4) hx.le
    _ = 96 * ((r : ℝ) - s) * saddleRadius r := by ring

/-! ### Products of ratios -/

theorem abs_prod_sub_pow_le {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (u : ℕ → ℝ) :
    ∀ h : ℕ, (∀ j < h, |u j - ρ| ≤ δ * ρ) →
      |∏ j ∈ Finset.range h, u j - ρ ^ h| ≤ ((2 : ℝ) ^ h - 1) * δ * ρ ^ h := by
  intro h
  induction h with
  | zero => intro _; simp
  | succ h ih =>
    intro hu
    have ih' := ih (fun j hj ↦ hu j (by omega))
    have hh := hu h (by omega)
    rw [Finset.prod_range_succ, pow_succ]
    have hA : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
    have hB : 0 ≤ ρ ^ h := pow_nonneg hρ h
    have hP : |∏ j ∈ Finset.range h, u j| ≤ (1 + ((2 : ℝ) ^ h - 1) * δ) * ρ ^ h := by
      have := abs_sub_abs_le_abs_sub (∏ j ∈ Finset.range h, u j) (ρ ^ h)
      rw [abs_of_nonneg hB] at this
      linarith
    have hX : 0 ≤ (1 + ((2 : ℝ) ^ h - 1) * δ) * ρ ^ h :=
      mul_nonneg (by nlinarith) hB
    calc |(∏ j ∈ Finset.range h, u j) * u h - ρ ^ h * ρ|
        = |(∏ j ∈ Finset.range h, u j) * (u h - ρ) + ρ * ((∏ j ∈ Finset.range h, u j) - ρ ^ h)| := by
          ring_nf
      _ ≤ |∏ j ∈ Finset.range h, u j| * |u h - ρ| +
          ρ * |(∏ j ∈ Finset.range h, u j) - ρ ^ h| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hρ]
      _ ≤ ((1 + ((2 : ℝ) ^ h - 1) * δ) * ρ ^ h) * (δ * ρ) +
          ρ * (((2 : ℝ) ^ h - 1) * δ * ρ ^ h) := by
          refine add_le_add (mul_le_mul hP hh (abs_nonneg _) hX)
            (mul_le_mul_of_nonneg_left ih' hρ)
      _ ≤ ((2 : ℝ) ^ (h + 1) - 1) * δ * (ρ ^ h * ρ) := by
          have hkey : ((2 : ℝ) ^ (h + 1) - 1) * δ * (ρ ^ h * ρ) -
              (((1 + ((2 : ℝ) ^ h - 1) * δ) * ρ ^ h) * (δ * ρ) +
                ρ * (((2 : ℝ) ^ h - 1) * δ * ρ ^ h)) =
              ((2 : ℝ) ^ h - 1) * (1 - δ) * (δ * ρ ^ h * ρ) := by
            rw [pow_succ]
            ring
          have hnn : 0 ≤ ((2 : ℝ) ^ h - 1) * (1 - δ) * (δ * ρ ^ h * ρ) :=
            mul_nonneg (mul_nonneg (by linarith) (by linarith))
              (mul_nonneg (mul_nonneg hδ hB) hρ)
          linarith

/-! ### The ratios `c_{r-h}/c_r` -/

private theorem criticalCoefficient_pos_real (r : ℕ) : (0 : ℝ) < criticalCoefficient r := by
  exact_mod_cast criticalCoefficient_pos r

private theorem criticalCoefficient_ratio_telescope (r : ℕ) :
    ∀ h : ℕ, h ≤ r → (criticalCoefficient (r - h) : ℝ) / criticalCoefficient r =
      ∏ j ∈ Finset.range h,
        (criticalCoefficient (r - j - 1) : ℝ) / criticalCoefficient (r - j) := by
  intro h
  induction h with
  | zero =>
    intro _
    simp [div_self (criticalCoefficient_pos_real r).ne']
  | succ h ih =>
    intro hh
    rw [Finset.prod_range_succ, ← ih (by omega), show r - (h + 1) = r - h - 1 by omega]
    have h1 := (criticalCoefficient_pos_real (r - h)).ne'
    have h2 := (criticalCoefficient_pos_real r).ne'
    field_simp

/-- `c_{r-h}/c_r = ρ^h (1 + O(1/r))` for `h ≤ 4`, where `ρ` is the saddle point of rank `r`. -/
theorem criticalCoefficient_ratio_pow_error :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 0 < N ∧ ∀ r : ℕ, N ≤ r → ∀ h : ℕ, h ≤ 4 →
      |(criticalCoefficient (r - h) : ℝ) / criticalCoefficient r - saddleRadius r ^ h| ≤
        K * saddleRadius r ^ h / r := by
  obtain ⟨C, hC, N0, hN0, hs⟩ := criticalCoefficient_shifted_ratio_absolute_error
  set D : ℝ := 2 * C + 288 with hD
  obtain ⟨M, hM⟩ := exists_nat_ge D
  refine ⟨15 * D, by positivity, N0 + M + 8, by omega, fun r hr h hh ↦ ?_⟩
  have hr0 : 0 < r := by omega
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
  have hMr : (M : ℝ) ≤ r := by exact_mod_cast (show M ≤ r by omega)
  have hρ := saddleRadius_pos r hr0
  set δ : ℝ := D / r with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one hrR]; linarith
  have hu : ∀ j < h, |(criticalCoefficient (r - j - 1) : ℝ) / criticalCoefficient (r - j) -
      saddleRadius r| ≤ δ * saddleRadius r := by
    intro j hj
    have hj3 : j ≤ 3 := by omega
    have hrj : ((r - j : ℕ) : ℝ) = (r : ℝ) - j := by rw [Nat.cast_sub (by omega)]
    have hjR : (j : ℝ) ≤ 3 := by exact_mod_cast hj3
    have hr8 : (8 : ℝ) ≤ r := by exact_mod_cast (show 8 ≤ r by omega)
    have hrjpos : (0 : ℝ) < ((r - j : ℕ) : ℝ) := by rw [hrj]; linarith
    have h1 := hs (r - j) (by omega)
    have hsub := saddleRadius_sub_le (s := r - j) (r := r) (by omega) (by omega)
    rw [hrj] at hsub
    have hρj := saddleRadius_pos (r - j) (by omega)
    set x := (criticalCoefficient (r - j - 1) : ℝ) / criticalCoefficient (r - j)
    have h1' : |x - saddleRadius (r - j)| * ((r : ℝ) - j) ≤ C * saddleRadius (r - j) := by
      rw [← hrj]
      exact (le_div_iff₀ hrjpos).mp (by simpa [mul_div_assoc] using h1)
    have h2 : (saddleRadius r - saddleRadius (r - j)) * r ≤ 96 * j * saddleRadius r := by
      have := (le_div_iff₀ hrR).mp hsub.2
      nlinarith
    have habs : |x - saddleRadius r| ≤ |x - saddleRadius (r - j)| +
        (saddleRadius r - saddleRadius (r - j)) := by
      calc |x - saddleRadius r| = |(x - saddleRadius (r - j)) +
            (saddleRadius (r - j) - saddleRadius r)| := by ring_nf
        _ ≤ |x - saddleRadius (r - j)| + |saddleRadius (r - j) - saddleRadius r| :=
            abs_add_le _ _
        _ = _ := by rw [abs_sub_comm (saddleRadius (r - j)) (saddleRadius r), abs_of_nonneg hsub.1]
    rw [hδ, div_mul_eq_mul_div, le_div_iff₀ hrR]
    have hhalf : (r : ℝ) ≤ 2 * ((r : ℝ) - j) := by linarith
    have hA : |x - saddleRadius (r - j)| * r ≤ 2 * (C * saddleRadius r) := by
      calc |x - saddleRadius (r - j)| * r
          ≤ |x - saddleRadius (r - j)| * (2 * ((r : ℝ) - j)) :=
            mul_le_mul_of_nonneg_left hhalf (abs_nonneg _)
        _ = 2 * (|x - saddleRadius (r - j)| * ((r : ℝ) - j)) := by ring
        _ ≤ 2 * (C * saddleRadius (r - j)) := by linarith
        _ ≤ 2 * (C * saddleRadius r) := by nlinarith [hsub.1]
    have hB : 96 * (j : ℝ) * saddleRadius r ≤ 288 * saddleRadius r := by nlinarith
    calc |x - saddleRadius r| * r
        ≤ (|x - saddleRadius (r - j)| + (saddleRadius r - saddleRadius (r - j))) * r :=
          mul_le_mul_of_nonneg_right habs hrR.le
      _ = |x - saddleRadius (r - j)| * r + (saddleRadius r - saddleRadius (r - j)) * r := by
          ring
      _ ≤ D * saddleRadius r := by rw [hD]; linarith
  rw [criticalCoefficient_ratio_telescope r h (by omega)]
  have hprod := abs_prod_sub_pow_le hρ.le hδ0 hδ1 _ h hu
  have h16 : (2 : ℝ) ^ h ≤ 16 := by
    calc (2 : ℝ) ^ h ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hh
      _ = 16 := by norm_num
  have hpow : 0 ≤ saddleRadius r ^ h := pow_nonneg hρ.le h
  refine hprod.trans ?_
  rw [hδ]
  have : ((2 : ℝ) ^ h - 1) * (D / r) * saddleRadius r ^ h ≤ 15 * (D / r) * saddleRadius r ^ h :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hpow
  refine this.trans (le_of_eq ?_)
  field_simp

/-! ### The mean and variance of `d8 + e8` -/

/-- The mean of `d8 + e8` over the profiles of rank `r`, weighted by profile weight. -/
def kernelRankMean (r : ℕ) : ℝ :=
  profileSum r (fun p ↦ (p.kernelRank : ℝ)) / criticalCoefficient r

/-- The variance of `d8 + e8` over the profiles of rank `r`, weighted by profile weight. -/
def kernelRankVariance (r : ℕ) : ℝ :=
  profileSum r (fun p ↦ ((p.kernelRank : ℝ) - kernelRankMean r) ^ 2) / criticalCoefficient r

private theorem kernelRankMean_formula (s : ℕ) :
    kernelRankMean (s + 4) = (s + 4 : ℝ) / 4 -
      (criticalCoefficient (s + 3) : ℝ) / criticalCoefficient (s + 4) / 8 +
      (criticalCoefficient (s + 2) : ℝ) / criticalCoefficient (s + 4) / 24 := by
  have hc := (criticalCoefficient_pos_real (s + 4)).ne'
  unfold kernelRankMean
  rw [profileSum_orbitKernelRank]
  field_simp

private theorem kernelRankVariance_formula (s : ℕ) :
    kernelRankVariance (s + 4) =
      (criticalCoefficient s : ℝ) / criticalCoefficient (s + 4) / 576 -
      (criticalCoefficient (s + 1) : ℝ) / criticalCoefficient (s + 4) / 96 +
      11 * ((criticalCoefficient (s + 2) : ℝ) / criticalCoefficient (s + 4)) / 192 +
      (criticalCoefficient (s + 3) : ℝ) / criticalCoefficient (s + 4) / 32 -
      (kernelRankMean (s + 4) - (s + 4 : ℝ) / 4) ^ 2 := by
  have hc := (criticalCoefficient_pos_real (s + 4)).ne'
  set μ := kernelRankMean (s + 4) with hμ
  have hsum : profileSum (s + 4) (fun p ↦ (p.kernelRank : ℝ)) =
      μ * criticalCoefficient (s + 4) := by
    rw [hμ, kernelRankMean]
    field_simp
  have hexp : profileSum (s + 4) (fun p ↦ ((p.kernelRank : ℝ) - μ) ^ 2) =
      profileSum (s + 4) (fun p ↦ ((p.kernelRank : ℝ) - (s + 4 : ℝ) / 4) ^ 2) +
        (-2 * (μ - (s + 4 : ℝ) / 4)) * profileSum (s + 4) (fun p ↦ (p.kernelRank : ℝ)) +
        (μ ^ 2 - ((s + 4 : ℝ) / 4) ^ 2) * profileSum (s + 4) (fun _ ↦ 1) := by
    rw [← profileSum_const_mul, ← profileSum_const_mul, ← profileSum_add, ← profileSum_add]
    refine profileSum_congr _ fun p _ ↦ ?_
    ring
  unfold kernelRankVariance
  rw [hexp, profileSum_orbitKernelRank_sq, hsum, profileSum_one]
  field_simp
  ring

private theorem rho_sq_error (r : ℕ) (hr : 0 < r) :
    |saddleRadius r ^ 2 + 16 - saddleScale r ^ 2| ≤ 304 / saddleScale r := by
  have hx := saddleScale_pos r hr
  have hx1 := one_le_saddleScale r hr
  have hρ := saddleRadius_pos r hr
  have hle := saddleRadius_le_scale r hr
  have hq := saddleRadius_quartic r hr
  have hid : (saddleRadius r ^ 2 + 16 - saddleScale r ^ 2) *
      (saddleRadius r ^ 2 + 16 + saddleScale r ^ 2) = 256 - 48 * saddleRadius r := by
    linear_combination hq
  have hpos : saddleScale r ^ 2 ≤ saddleRadius r ^ 2 + 16 + saddleScale r ^ 2 := by
    nlinarith [sq_nonneg (saddleRadius r)]
  have habs : |saddleRadius r ^ 2 + 16 - saddleScale r ^ 2| *
      (saddleRadius r ^ 2 + 16 + saddleScale r ^ 2) ≤ 256 + 48 * saddleRadius r := by
    rw [← abs_of_pos (show (0 : ℝ) < saddleRadius r ^ 2 + 16 + saddleScale r ^ 2 by positivity),
      ← abs_mul, hid, abs_le]
    constructor <;> linarith
  rw [le_div_iff₀ hx]
  have h2 : |saddleRadius r ^ 2 + 16 - saddleScale r ^ 2| * saddleScale r ^ 2 ≤
      256 + 48 * saddleRadius r :=
    (mul_le_mul_of_nonneg_left hpos (abs_nonneg _)).trans habs
  have hxx : saddleScale r ≤ saddleScale r ^ 2 := by nlinarith
  have h3 : |saddleRadius r ^ 2 + 16 - saddleScale r ^ 2| * saddleScale r ≤
      |saddleRadius r ^ 2 + 16 - saddleScale r ^ 2| * saddleScale r ^ 2 :=
    mul_le_mul_of_nonneg_left hxx (abs_nonneg _)
  nlinarith

/-- The ratio bounds in terms of `ξ = (96r)^{1/4}`: `|c_{r-h}/c_r - ρ^h| ≤ A ξ^{h-4}`. -/
private theorem ratio_scale_bounds :
    ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, 4 ≤ N ∧ ∀ s : ℕ, N ≤ s + 4 →
      |(criticalCoefficient (s + 3) : ℝ) / criticalCoefficient (s + 4) - saddleRadius (s + 4)| *
          saddleScale (s + 4) ^ 3 ≤ A ∧
      |(criticalCoefficient (s + 2) : ℝ) / criticalCoefficient (s + 4) -
          saddleRadius (s + 4) ^ 2| * saddleScale (s + 4) ^ 2 ≤ A ∧
      |(criticalCoefficient (s + 1) : ℝ) / criticalCoefficient (s + 4) -
          saddleRadius (s + 4) ^ 3| * saddleScale (s + 4) ≤ A ∧
      |(criticalCoefficient s : ℝ) / criticalCoefficient (s + 4) - saddleRadius (s + 4) ^ 4| ≤
          A := by
  obtain ⟨K, hK, N, hN, h⟩ := criticalCoefficient_ratio_pow_error
  refine ⟨96 * K, by positivity, N + 4, by omega, fun s hs ↦ ?_⟩
  have hr : 0 < s + 4 := by omega
  have hrR : (0 : ℝ) < ((s + 4 : ℕ) : ℝ) := by exact_mod_cast hr
  have hx := saddleScale_pos (s + 4) hr
  have hx4 := saddleScale_pow_four (s + 4)
  have hρ := saddleRadius_pos (s + 4) hr
  have hle := saddleRadius_le_scale (s + 4) hr
  have key : ∀ k : ℕ, k ≤ 4 → saddleRadius (s + 4) ^ k * saddleScale (s + 4) ^ (4 - k) ≤
      96 * ((s + 4 : ℕ) : ℝ) := by
    intro k hk
    rw [← hx4]
    calc saddleRadius (s + 4) ^ k * saddleScale (s + 4) ^ (4 - k)
        ≤ saddleScale (s + 4) ^ k * saddleScale (s + 4) ^ (4 - k) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ.le hle k) (by positivity)
      _ = saddleScale (s + 4) ^ 4 := by rw [← pow_add]; congr 1; omega
  have bound : ∀ k : ℕ, k ≤ 4 →
      |(criticalCoefficient (s + 4 - k) : ℝ) / criticalCoefficient (s + 4) -
          saddleRadius (s + 4) ^ k| * saddleScale (s + 4) ^ (4 - k) ≤ 96 * K := by
    intro k hk
    have hk' := h (s + 4) (by omega) k hk
    calc _ ≤ K * saddleRadius (s + 4) ^ k / ((s + 4 : ℕ) : ℝ) * saddleScale (s + 4) ^ (4 - k) :=
          mul_le_mul_of_nonneg_right hk' (by positivity)
      _ = K * (saddleRadius (s + 4) ^ k * saddleScale (s + 4) ^ (4 - k)) /
            ((s + 4 : ℕ) : ℝ) := by ring
      _ ≤ K * (96 * ((s + 4 : ℕ) : ℝ)) / ((s + 4 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (key k hk) hK.le) hrR.le
      _ = 96 * K := by field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using bound 1 (by norm_num)
  · simpa using bound 2 (by norm_num)
  · simpa using bound 3 (by norm_num)
  · simpa using bound 4 (by norm_num)

/-- The mean of `d8 + e8` over the profiles of rank `r`: with `ξ = (96r)^{1/4}`, it is
`r/4 + ξ²/24 - ξ/8 - 2/3 + O(1/ξ)`. -/
theorem kernelRankMean_error :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 0 < N ∧ ∀ r : ℕ, N ≤ r →
      |kernelRankMean r - ((r : ℝ) / 4 + saddleScale r ^ 2 / 24 - saddleScale r / 8 - 2 / 3)| ≤
        K / saddleScale r := by
  obtain ⟨A, hA, N, hN, h⟩ := ratio_scale_bounds
  refine ⟨A + 26, by positivity, N, by omega, fun r hr ↦ ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 4 := ⟨r - 4, by omega⟩
  obtain ⟨h1, h2, -, -⟩ := h s hr
  have hr0 : 0 < s + 4 := by omega
  have hx := saddleScale_pos (s + 4) hr0
  have hx1 := one_le_saddleScale (s + 4) hr0
  have hρ := saddleRadius_pos (s + 4) hr0
  have hsc := saddleRadius_scale_error (s + 4) hr0
  have hsq := rho_sq_error (s + 4) hr0
  rw [kernelRankMean_formula]
  set x := saddleScale (s + 4)
  set ρ := saddleRadius (s + 4)
  set R1 := (criticalCoefficient (s + 3) : ℝ) / criticalCoefficient (s + 4)
  set R2 := (criticalCoefficient (s + 2) : ℝ) / criticalCoefficient (s + 4)
  have hx3 : x ≤ x ^ 3 := le_self_pow₀ hx1 (by norm_num)
  have hx2 : x ≤ x ^ 2 := le_self_pow₀ hx1 (by norm_num)
  have e1 : |R1 - ρ| * x ≤ A := by
    calc |R1 - ρ| * x ≤ |R1 - ρ| * x ^ 3 := mul_le_mul_of_nonneg_left hx3 (abs_nonneg _)
      _ ≤ A := h1
  have e2 : |R2 - ρ ^ 2| * x ≤ A := by
    calc |R2 - ρ ^ 2| * x ≤ |R2 - ρ ^ 2| * x ^ 2 := mul_le_mul_of_nonneg_left hx2 (abs_nonneg _)
      _ ≤ A := h2
  have e3 : |ρ - x| * x ≤ 80 := by
    rw [abs_sub_comm, abs_of_nonneg hsc.1]
    have := (le_div_iff₀ hx).mp hsc.2
    linarith
  have e4 : |ρ ^ 2 + 16 - x ^ 2| * x ≤ 304 := (le_div_iff₀ hx).mp hsq
  have hcast : ((s + 4 : ℕ) : ℝ) = (s : ℝ) + 4 := by push_cast; ring
  rw [hcast, le_div_iff₀ hx]
  have hid : (s + 4 : ℝ) / 4 - R1 / 8 + R2 / 24 - ((s + 4 : ℝ) / 4 + x ^ 2 / 24 - x / 8 - 2 / 3) =
      -(R1 - ρ) / 8 - (ρ - x) / 8 + (R2 - ρ ^ 2) / 24 + (ρ ^ 2 + 16 - x ^ 2) / 24 := by ring
  rw [hid]
  have habs : |-(R1 - ρ) / 8 - (ρ - x) / 8 + (R2 - ρ ^ 2) / 24 + (ρ ^ 2 + 16 - x ^ 2) / 24| ≤
      |R1 - ρ| / 8 + |ρ - x| / 8 + |R2 - ρ ^ 2| / 24 + |ρ ^ 2 + 16 - x ^ 2| / 24 := by
    have a1 := abs_add_le (-(R1 - ρ) / 8 - (ρ - x) / 8 + (R2 - ρ ^ 2) / 24)
      ((ρ ^ 2 + 16 - x ^ 2) / 24)
    have a2 := abs_add_le (-(R1 - ρ) / 8 - (ρ - x) / 8) ((R2 - ρ ^ 2) / 24)
    have a3 := abs_sub (-(R1 - ρ) / 8) ((ρ - x) / 8)
    simp only [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_of_pos (by norm_num : (0 : ℝ) < 24)] at a1 a2 a3 ⊢
    linarith
  have hfin : (|R1 - ρ| / 8 + |ρ - x| / 8 + |R2 - ρ ^ 2| / 24 + |ρ ^ 2 + 16 - x ^ 2| / 24) * x ≤
      A + 26 := by
    nlinarith
  calc _ ≤ (|R1 - ρ| / 8 + |ρ - x| / 8 + |R2 - ρ ^ 2| / 24 + |ρ ^ 2 + 16 - x ^ 2| / 24) * x :=
        mul_le_mul_of_nonneg_right habs hx.le
    _ ≤ A + 26 := hfin

/-- The variance of `d8 + e8` over the profiles of rank `r`: with `ξ = (96r)^{1/4}`, it is
`ξ²/24 + O(ξ)`. -/
theorem kernelRankVariance_error :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 0 < N ∧ ∀ r : ℕ, N ≤ r →
      |kernelRankVariance r - saddleScale r ^ 2 / 24| ≤ K * saddleScale r := by
  obtain ⟨A, hA, N, hN, h⟩ := ratio_scale_bounds
  set B : ℝ := 2 * A + A ^ 2 + 20 with hB
  refine ⟨B, by positivity, N, by omega, fun r hr ↦ ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 4 := ⟨r - 4, by omega⟩
  obtain ⟨h1, h2, h3, h4⟩ := h s hr
  have hr0 : 0 < s + 4 := by omega
  have hx := saddleScale_pos (s + 4) hr0
  have hx1 := one_le_saddleScale (s + 4) hr0
  have hρ := saddleRadius_pos (s + 4) hr0
  have hle := saddleRadius_le_scale (s + 4) hr0
  have hsq := rho_sq_error (s + 4) hr0
  rw [kernelRankVariance_formula, kernelRankMean_formula]
  set x := saddleScale (s + 4)
  set ρ := saddleRadius (s + 4)
  set R1 := (criticalCoefficient (s + 3) : ℝ) / criticalCoefficient (s + 4)
  set R2 := (criticalCoefficient (s + 2) : ℝ) / criticalCoefficient (s + 4)
  set R3 := (criticalCoefficient (s + 1) : ℝ) / criticalCoefficient (s + 4)
  set R4 := (criticalCoefficient s : ℝ) / criticalCoefficient (s + 4)
  set e1 := R1 - ρ
  set e2 := R2 - ρ ^ 2
  set e3 := R3 - ρ ^ 3
  set e4 := R4 - ρ ^ 4
  have hid : R4 / 576 - R3 / 96 + 11 * R2 / 192 + R1 / 32 -
      ((s + 4 : ℝ) / 4 - R1 / 8 + R2 / 24 - (s + 4 : ℝ) / 4) ^ 2 - x ^ 2 / 24 =
      (e4 - 2 * ρ ^ 2 * e2 - e2 ^ 2) / 576 - (e3 - ρ * e2 - ρ ^ 2 * e1 - e1 * e2) / 96 +
        (e2 - 2 * ρ * e1 - e1 ^ 2) / 64 + e2 / 24 + e1 / 32 + ρ / 32 +
        (ρ ^ 2 + 16 - x ^ 2) / 24 - 2 / 3 := by
    simp only [e1, e2, e3, e4]
    ring
  rw [hid]
  -- bounds on the error atoms
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
  have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ hx1
  have b1 : |e1| ≤ A := (le_mul_of_one_le_right (abs_nonneg _) hx3).trans h1
  have b2 : |e2| ≤ A := (le_mul_of_one_le_right (abs_nonneg _) hx2).trans h2
  have b3 : |e3| ≤ A := (le_mul_of_one_le_right (abs_nonneg _) hx1).trans h3
  have b4 : |e4| ≤ A := h4
  have hρ2 : ρ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hρ.le hle 2
  have b22 : |ρ ^ 2 * e2| ≤ A := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right hρ2 (abs_nonneg _)).trans (by linarith [h2])
  have b12 : |ρ * e2| ≤ A := by
    rw [abs_mul, abs_of_nonneg hρ.le]
    have : ρ ≤ x ^ 2 := hle.trans (le_self_pow₀ hx1 (by norm_num))
    exact (mul_le_mul_of_nonneg_right this (abs_nonneg _)).trans (by linarith [h2])
  have hρ3 : ρ ^ 2 ≤ x ^ 3 := hρ2.trans (pow_le_pow_right₀ hx1 (by norm_num))
  have b21 : |ρ ^ 2 * e1| ≤ A := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right hρ3 (abs_nonneg _)).trans (by linarith [h1])
  have b11 : |ρ * e1| ≤ A := by
    rw [abs_mul, abs_of_nonneg hρ.le]
    have : ρ ≤ x ^ 3 := hle.trans (le_self_pow₀ hx1 (by norm_num))
    exact (mul_le_mul_of_nonneg_right this (abs_nonneg _)).trans (by linarith [h1])
  have bsq2 : |e2 ^ 2| ≤ A ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) b2 2
  have bsq1 : |e1 ^ 2| ≤ A ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) b1 2
  have b1e2 : |e1 * e2| ≤ A ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul b1 b2 (abs_nonneg _) hA.le
  have e5 : |ρ ^ 2 + 16 - x ^ 2| ≤ 304 := by
    have := (le_div_iff₀ hx).mp hsq
    nlinarith [abs_nonneg (ρ ^ 2 + 16 - x ^ 2)]
  have hB19 : 2 * A + A ^ 2 + 19 ≤ (2 * A + A ^ 2 + 19) * x :=
    le_mul_of_one_le_right (by positivity) hx1
  have hBx : 2 * A + A ^ 2 + 19 + x ≤ B * x := by rw [hB]; linarith
  have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
  rw [abs_le] at b1 b2 b3 b4 b22 b12 b21 b11 bsq2 bsq1 b1e2 e5 ⊢
  constructor <;> linarith [hρ.le, hle]

end SymmetricSubgroupAsymptotics

end
