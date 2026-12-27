module

public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedCoefficientExpansion
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.CriticalClassWeights
public import SymmetricSubgroupAsymptotics.Counting.CriticalProfileStatistics

@[expose] public section

/-!
# The ratios of the class coefficients

Let `ρ̃_R` be half the saddle of `exp(x/2 + 7x²/24 + x⁴/192)` at rank `R` (`classRadius`), so
that `ρ̃_R` is the saddle of `exp(x + 7x²/6 + x⁴/12)`, the generating function of the class
coefficients `c̃_R`. As for the profile weights, the two endpoints of the amplitude of the saddle
integral extract `c̃_R` and `c̃_{R-1}` on the same circle (`weightedCoefficient_shifted_ratio_eq`),
so `c̃_{R-1}/c̃_R = ρ̃_R (1 + O(1/R))` (`classCoefficient_shifted_ratio_error`), and
`c̃_{R-h}/c̃_R = ρ̃_R^h (1 + O(1/R))` for `h ≤ 4` (`classCoefficient_ratio_pow_error`).
With `L = (48R)^{1/4}`, the approximate saddle `L - 7/L` of `exp(x/2 + 7x²/24 + x⁴/192)` gives
`ρ̃_R = L/2 + O(1/L)` and `ρ̃_R² = L²/4 - 7/2 + O(1/L)` (`classRadius_expansion`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace SymmetricSubgroupAsymptotics

open OrderMoments

/-! ### The shifted coefficient at the same radius -/

/-- The normalized quartic integral is affine in its amplitude. -/
theorem normalizedQuarticIntegral_affine (b c ρ d : ℝ) :
    normalizedQuarticIntegral b c ρ d =
      (1 - d) * normalizedQuarticIntegral b c ρ 0 + d * normalizedQuarticIntegral b c ρ 1 := by
  have hk : quarticRealKernel b c ρ d =
      fun θ ↦ (1 - d) * quarticRealKernel b c ρ 0 θ + d * quarticRealKernel b c ρ 1 θ := by
    funext θ
    unfold quarticRealKernel
    ring
  have h0 := ((continuous_quarticRealKernel (b := b) (c := c) ρ 0).const_mul
    (1 - d)).intervalIntegrable (μ := volume) (-Real.pi) Real.pi
  have h1 := ((continuous_quarticRealKernel (b := b) (c := c) ρ 1).const_mul
    d).intervalIntegrable (μ := volume) (-Real.pi) Real.pi
  unfold normalizedQuarticIntegral
  rw [hk, intervalIntegral.integral_add h0 h1]
  simp only [intervalIntegral.integral_const_mul]
  ring

/-- The ratio `C_{r-1}(s)/(ρ C_r(s))` is the ratio of the saddle integrals with amplitudes one
and zero, at the saddle `ρ` of rank `r`. -/
theorem weightedCoefficient_shifted_ratio_eq (s r : ℕ) (hr : 0 < r) :
    (weightedCriticalCoefficient s (r - 1) : ℝ) /
        (weightedRadius s r * (weightedCriticalCoefficient s r : ℝ)) =
      normalizedQuarticIntegral (weightedQuadratic s) (weightedQuartic s) (weightedRadius s r) 1 /
        normalizedQuarticIntegral (weightedQuadratic s) (weightedQuartic s)
          (weightedRadius s r) 0 := by
  have h0 := weightedParityCoefficient_eq_saddle s 0 r (by norm_num) hr
  have h1 := weightedParityCoefficient_eq_saddle s 1 r le_rfl hr
  have hb := (weightedQuadratic_pos s).le
  have hc := (weightedQuartic_pos s).le
  have hκ := weightedShift_pos s
  have hρ : 0 < weightedRadius s r := quarticRadius_pos hb hc r hr
  have hV : 0 < quarticVariance (weightedQuadratic s) (weightedQuartic s) (weightedRadius s r) :=
    quarticVariance_pos hb hc hρ
  have hC0 : (0 : ℝ) < weightedCriticalCoefficient s r := by
    exact_mod_cast weightedCriticalCoefficient_pos s r
  have hp0 : (weightedParityCoefficient s 0 r : ℝ) = weightedCriticalCoefficient s r := by
    unfold weightedParityCoefficient
    rw [if_neg (fun h ↦ absurd h.1 (by norm_num)), add_zero]
  have hp1 : (weightedParityCoefficient s 1 r : ℝ) =
      weightedCriticalCoefficient s r + weightedShift s * weightedCriticalCoefficient s (r - 1) := by
    unfold weightedParityCoefficient weightedShift
    rw [if_pos ⟨rfl, hr⟩]
    push_cast
    ring
  have ha0 : weightedAmplitude s 0 (weightedRadius s r) = 0 := by simp [weightedAmplitude]
  have ha1 : weightedAmplitude s 1 (weightedRadius s r) =
      weightedShift s * weightedRadius s r / (1 + weightedShift s * weightedRadius s r) := by
    simp [weightedAmplitude]
  rw [hp0, ha0, pow_zero, one_mul] at h0
  rw [hp1, ha1, pow_one] at h1
  set b := weightedQuadratic s
  set c := weightedQuartic s
  set κ := weightedShift s
  set ρ := weightedRadius s r
  set E := Real.exp (quarticPolynomial b c ρ)
  set D := ρ ^ r * Real.sqrt (2 * Real.pi * quarticVariance b c ρ) with hD
  have hDpos : 0 < D := by
    rw [hD]
    exact mul_pos (pow_pos hρ r) (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) hV))
  have hEpos : 0 < E := Real.exp_pos _
  have hκρ : 0 < 1 + κ * ρ := by have := mul_pos hκ hρ; linarith
  have hκρ' : 1 + κ * ρ ≠ 0 := hκρ.ne'
  have hlin : (1 + κ * ρ) * normalizedQuarticIntegral b c ρ (κ * ρ / (1 + κ * ρ)) =
      normalizedQuarticIntegral b c ρ 0 + κ * ρ * normalizedQuarticIntegral b c ρ 1 := by
    rw [normalizedQuarticIntegral_affine b c ρ (κ * ρ / (1 + κ * ρ))]
    field_simp
    ring
  have hI0 : 0 < normalizedQuarticIntegral b c ρ 0 := by
    have h := hC0
    rw [h0] at h
    by_contra hn
    have hn' : normalizedQuarticIntegral b c ρ 0 ≤ 0 := not_lt.mp hn
    have hED : 0 < E / D := div_pos hEpos hDpos
    nlinarith
  have hC1 : (weightedCriticalCoefficient s (r - 1) : ℝ) =
      E / D * ρ * normalizedQuarticIntegral b c ρ 1 := by
    have h1' : (weightedCriticalCoefficient s r : ℝ) + κ * weightedCriticalCoefficient s (r - 1) =
        E / D * ((1 + κ * ρ) * normalizedQuarticIntegral b c ρ (κ * ρ / (1 + κ * ρ))) := by
      rw [h1]
      ring
    rw [hlin, h0] at h1'
    have hz : κ * ((weightedCriticalCoefficient s (r - 1) : ℝ) -
        E / D * ρ * normalizedQuarticIntegral b c ρ 1) = 0 := by
      linear_combination h1'
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h hκ.ne'
    · linarith
  rw [hC1, h0, div_eq_div_iff (mul_pos hρ (mul_pos (div_pos hEpos hDpos) hI0)).ne' hI0.ne']
  ring

/-- Two numbers within `δ ≤ 1/2` of one have a ratio within `4δ` of one. -/
theorem abs_div_sub_one_le_four_mul {a b δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (ha : |a - 1| ≤ δ) (hb : |b - 1| ≤ δ) : |a / b - 1| ≤ 4 * δ := by
  have hb0 : 0 < b := by have := (abs_le.mp hb).1; linarith
  have hbhalf : 1 / 2 ≤ b := by have := (abs_le.mp hb).1; linarith
  have hab : |a - b| ≤ 2 * δ := by
    calc
      |a - b| = |(a - 1) - (b - 1)| := by congr 1; ring
      _ ≤ |a - 1| + |b - 1| := abs_sub _ _
      _ ≤ 2 * δ := by linarith
  calc
    |a / b - 1| = |a - b| / b := by rw [← div_self hb0.ne', ← sub_div, abs_div, abs_of_pos hb0]
    _ ≤ (2 * δ) / b := div_le_div_of_nonneg_right hab hb0.le
    _ ≤ 4 * δ := by apply (div_le_iff₀ hb0).mpr; nlinarith

/-- `C_{r-1}(s)/C_r(s) = ρ (1 + O(1/r))`, where `ρ` is the saddle of rank `r`. -/
theorem weightedCoefficient_shifted_ratio_error (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ r : ℕ, N ≤ r →
      |(weightedCriticalCoefficient s (r - 1) : ℝ) / weightedCriticalCoefficient s r -
          weightedRadius s r| ≤ C * weightedRadius s r / r := by
  obtain ⟨C, hC, N, hN, h⟩ := normalizedQuarticIntegral_rank_error
    (weightedQuadratic_pos s).le (weightedQuartic_pos s).le
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C)
  refine ⟨4 * C, by linarith, max N M, le_trans hN (le_max_left _ _), fun r hr ↦ ?_⟩
  have hrN : N ≤ r := le_trans (le_max_left _ _) hr
  have hr0 : 0 < r := by omega
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hMr : (M : ℝ) ≤ r := by exact_mod_cast (le_trans (le_max_right _ _) hr)
  have hδ : C / (r : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hr']; linarith
  have hρ : 0 < weightedRadius s r :=
    quarticRadius_pos (weightedQuadratic_pos s).le (weightedQuartic_pos s).le r hr0
  have hC0 : (0 : ℝ) < weightedCriticalCoefficient s r := by
    exact_mod_cast weightedCriticalCoefficient_pos s r
  have h1 : |normalizedQuarticIntegral (weightedQuadratic s) (weightedQuartic s)
      (weightedRadius s r) 1 - 1| ≤ C / r := h r hrN 1 zero_le_one le_rfl
  have h0 : |normalizedQuarticIntegral (weightedQuadratic s) (weightedQuartic s)
      (weightedRadius s r) 0 - 1| ≤ C / r := h r hrN 0 le_rfl zero_le_one
  have hb := abs_div_sub_one_le_four_mul (div_nonneg hC.le hr'.le) hδ h1 h0
  rw [← weightedCoefficient_shifted_ratio_eq s r hr0] at hb
  have hid : (weightedCriticalCoefficient s (r - 1) : ℝ) / weightedCriticalCoefficient s r -
      weightedRadius s r = weightedRadius s r *
        ((weightedCriticalCoefficient s (r - 1) : ℝ) /
          (weightedRadius s r * weightedCriticalCoefficient s r) - 1) := by
    field_simp
  rw [hid, abs_mul, abs_of_pos hρ]
  calc _ ≤ weightedRadius s r * (4 * (C / r)) := mul_le_mul_of_nonneg_left hb hρ.le
    _ = 4 * C * weightedRadius s r / r := by ring

/-! ### The class radius -/

/-- The saddle of `exp(x + 7x²/6 + x⁴/12)` at rank `R`. -/
def classRadius (R : ℕ) : ℝ := weightedRadius 1 R / 2

theorem classRadius_pos {R : ℕ} (hR : 0 < R) : 0 < classRadius R :=
  div_pos (quarticRadius_pos (weightedQuadratic_pos 1).le (weightedQuartic_pos 1).le R hR)
    two_pos

theorem classCoefficient_eq_weighted (R : ℕ) :
    classCoefficient R = (2 : ℝ) ^ R * (weightedCriticalCoefficient 1 R : ℝ) := by
  rw [classCoefficient_eq, orderProfileCoefficient_eq]

/-- `c̃_{R-1}/c̃_R = ρ̃_R (1 + O(1/R))`. -/
theorem classCoefficient_shifted_ratio_error :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ R : ℕ, N ≤ R →
      |classCoefficient (R - 1) / classCoefficient R - classRadius R| ≤
        C * classRadius R / R := by
  obtain ⟨C, hC, N, hN, h⟩ := weightedCoefficient_shifted_ratio_error 1
  refine ⟨C, hC, N, hN, fun R hR ↦ ?_⟩
  have hR0 : 0 < R := by omega
  have hw : (0 : ℝ) < weightedCriticalCoefficient 1 R := by
    exact_mod_cast weightedCriticalCoefficient_pos 1 R
  have hq : classCoefficient (R - 1) / classCoefficient R =
      (weightedCriticalCoefficient 1 (R - 1) : ℝ) / weightedCriticalCoefficient 1 R / 2 := by
    rw [classCoefficient_eq_weighted, classCoefficient_eq_weighted]
    have h2 : (2 : ℝ) ^ R = 2 * 2 ^ (R - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h2]
    have h2' : (2 : ℝ) ^ (R - 1) ≠ 0 := by positivity
    have hw' : (weightedCriticalCoefficient 1 R : ℝ) ≠ 0 := hw.ne'
    field_simp <;> ring
  rw [hq]
  unfold classRadius
  have hR' := h R hR
  have hsplit : (weightedCriticalCoefficient 1 (R - 1) : ℝ) / weightedCriticalCoefficient 1 R / 2 -
      weightedRadius 1 R / 2 =
      ((weightedCriticalCoefficient 1 (R - 1) : ℝ) / weightedCriticalCoefficient 1 R -
        weightedRadius 1 R) / 2 := by ring
  rw [hsplit, abs_div, abs_two]
  calc _ ≤ C * weightedRadius 1 R / R / 2 := div_le_div_of_nonneg_right hR' (by norm_num)
    _ = _ := by ring

/-- The class radius increases, and `ρ̃_R - ρ̃_S ≤ (R - S) ρ̃_S / S`. -/
theorem classRadius_le_of_le {S R : ℕ} (hS : 0 < S) (hSR : S ≤ R) :
    classRadius S ≤ classRadius R ∧
      (classRadius R - classRadius S) * S ≤ ((R : ℝ) - S) * classRadius S := by
  have hb := (weightedQuadratic_pos 1).le
  have hc := (weightedQuartic_pos 1).le
  have hR : 0 < R := by omega
  have hx := quarticRadius_pos hb hc S hS
  have hy := quarticRadius_pos hb hc R hR
  have hmx := quarticMean_quarticRadius hb hc S hS
  have hmy := quarticMean_quarticRadius hb hc R hR
  unfold classRadius weightedRadius
  set b := weightedQuadratic 1
  set c := weightedQuartic 1
  set x := quarticRadius b c S
  set y := quarticRadius b c R
  have hSR' : (S : ℝ) ≤ R := by exact_mod_cast hSR
  have hxy : x ≤ y := by
    by_contra hlt
    have hlt' : y < x := not_le.mp hlt
    have := quarticMean_strictMonoOn hb hc (Set.mem_Ici.mpr hy.le) (Set.mem_Ici.mpr hx.le) hlt'
    linarith
  have key : x * ((R : ℝ) - S) - (y - x) * S =
      x * (y - x) * (2 * b * y + 4 * c * (x ^ 2 * y + x * y ^ 2 + y ^ 3)) := by
    rw [← hmx, ← hmy]
    unfold quarticMean
    ring
  have hnn : 0 ≤ x * (y - x) * (2 * b * y + 4 * c * (x ^ 2 * y + x * y ^ 2 + y ^ 3)) := by
    apply mul_nonneg (mul_nonneg hx.le (by linarith))
    positivity
  constructor
  · linarith
  · linarith

theorem classCoefficient_ratio_telescope (R : ℕ) :
    ∀ h : ℕ, h ≤ R → classCoefficient (R - h) / classCoefficient R =
      ∏ j ∈ Finset.range h, classCoefficient (R - j - 1) / classCoefficient (R - j) := by
  intro h
  induction h with
  | zero =>
    intro _
    simp [div_self (classCoefficient_pos R).ne']
  | succ h ih =>
    intro hh
    rw [Finset.prod_range_succ, ← ih (by omega), show R - (h + 1) = R - h - 1 by omega]
    have h1 := (classCoefficient_pos (R - h)).ne'
    have h2 := (classCoefficient_pos R).ne'
    field_simp

/-- `c̃_{R-h}/c̃_R = ρ̃_R^h (1 + O(1/R))` for `h ≤ 4`. -/
theorem classCoefficient_ratio_pow_error :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 0 < N ∧ ∀ R : ℕ, N ≤ R → ∀ h : ℕ, h ≤ 4 →
      |classCoefficient (R - h) / classCoefficient R - classRadius R ^ h| ≤
        K * classRadius R ^ h / R := by
  obtain ⟨C, hC, N0, hN0, hs⟩ := classCoefficient_shifted_ratio_error
  set D : ℝ := 2 * C + 6 with hD
  have hD0 : 0 < D := by rw [hD]; linarith
  obtain ⟨M, hM⟩ := exists_nat_ge D
  refine ⟨15 * D, by linarith, N0 + M + 8, by omega, fun R hR h hh ↦ ?_⟩
  have hR0 : 0 < R := by omega
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR0
  have hMR : (M : ℝ) ≤ R := by exact_mod_cast (show M ≤ R by omega)
  have hρ := classRadius_pos hR0
  set δ : ℝ := D / R with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact div_nonneg hD0.le hRR.le
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one hRR]; linarith
  have hu : ∀ j < h, |classCoefficient (R - j - 1) / classCoefficient (R - j) - classRadius R| ≤
      δ * classRadius R := by
    intro j hj
    have hj3 : j ≤ 3 := by omega
    have hRj : ((R - j : ℕ) : ℝ) = (R : ℝ) - j := by rw [Nat.cast_sub (by omega)]
    have hjR : (j : ℝ) ≤ 3 := by exact_mod_cast hj3
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hR8 : (8 : ℝ) ≤ R := by exact_mod_cast (show 8 ≤ R by omega)
    have hRjpos : (0 : ℝ) < ((R - j : ℕ) : ℝ) := by rw [hRj]; linarith
    have h1 := (le_div_iff₀ hRjpos).mp (hs (R - j) (by omega))
    obtain ⟨hmono, hsub⟩ := classRadius_le_of_le (S := R - j) (R := R) (by omega) (by omega)
    rw [hRj] at h1 hsub
    have hρj := classRadius_pos (show 0 < R - j by omega)
    set u := classCoefficient (R - j - 1) / classCoefficient (R - j)
    have hhalf : (R : ℝ) ≤ 2 * ((R : ℝ) - j) := by linarith
    have hdiff0 : 0 ≤ classRadius R - classRadius (R - j) := by linarith
    have hj3ρ : (j : ℝ) * classRadius (R - j) ≤ 3 * classRadius R := by
      have := mul_le_mul_of_nonneg_right hjR hρj.le
      linarith
    have h2 : (classRadius R - classRadius (R - j)) * R ≤ 6 * classRadius R := by
      calc (classRadius R - classRadius (R - j)) * R
          ≤ (classRadius R - classRadius (R - j)) * (2 * ((R : ℝ) - j)) :=
            mul_le_mul_of_nonneg_left hhalf hdiff0
        _ = 2 * ((classRadius R - classRadius (R - j)) * ((R : ℝ) - j)) := by ring
        _ ≤ 2 * (((R : ℝ) - ((R : ℝ) - j)) * classRadius (R - j)) := by linarith
        _ = 2 * (j * classRadius (R - j)) := by ring
        _ ≤ 2 * (3 * classRadius R) := by linarith
        _ = 6 * classRadius R := by ring
    have hA : |u - classRadius (R - j)| * R ≤ 2 * (C * classRadius R) := by
      have hCρ := mul_le_mul_of_nonneg_left hmono hC.le
      calc |u - classRadius (R - j)| * R
          ≤ |u - classRadius (R - j)| * (2 * ((R : ℝ) - j)) :=
            mul_le_mul_of_nonneg_left hhalf (abs_nonneg _)
        _ = 2 * (|u - classRadius (R - j)| * ((R : ℝ) - j)) := by ring
        _ ≤ 2 * (C * classRadius (R - j)) := by linarith
        _ ≤ 2 * (C * classRadius R) := by linarith
    have habs : |u - classRadius R| ≤
        |u - classRadius (R - j)| + (classRadius R - classRadius (R - j)) := by
      calc |u - classRadius R| =
            |(u - classRadius (R - j)) + (classRadius (R - j) - classRadius R)| := by
            congr 1
            ring
        _ ≤ |u - classRadius (R - j)| + |classRadius (R - j) - classRadius R| := abs_add_le _ _
        _ = _ := by rw [abs_sub_comm (classRadius (R - j)) (classRadius R), abs_of_nonneg hdiff0]
    rw [hδ, div_mul_eq_mul_div, le_div_iff₀ hRR]
    calc |u - classRadius R| * R
        ≤ (|u - classRadius (R - j)| + (classRadius R - classRadius (R - j))) * R :=
          mul_le_mul_of_nonneg_right habs hRR.le
      _ = |u - classRadius (R - j)| * R + (classRadius R - classRadius (R - j)) * R := by ring
      _ ≤ D * classRadius R := by rw [hD]; linarith
  rw [classCoefficient_ratio_telescope R h (by omega)]
  have hprod := abs_prod_sub_pow_le hρ.le hδ0 hδ1 _ h hu
  have h16 : (2 : ℝ) ^ h ≤ 16 := by
    calc (2 : ℝ) ^ h ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hh
      _ = 16 := by norm_num
  have hpow : 0 ≤ classRadius R ^ h := pow_nonneg hρ.le h
  refine hprod.trans ?_
  rw [hδ]
  have : ((2 : ℝ) ^ h - 1) * (D / R) * classRadius R ^ h ≤ 15 * (D / R) * classRadius R ^ h :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (div_nonneg hD0.le hRR.le)) hpow
  refine this.trans (le_of_eq ?_)
  field_simp

/-! ### The class radius against `L = (48R)^{1/4}` -/

/-- With `L = (48R)^{1/4}`, `ρ̃_R = L/2 + O(1/L)` and `ρ̃_R² = L²/4 - 7/2 + O(1/L)`. -/
theorem classRadius_expansion :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ R : ℕ, N ≤ R →
      8 ≤ weightedScale 1 R ∧ classRadius R ≤ weightedScale 1 R ∧
      |classRadius R - weightedScale 1 R / 2| ≤ 28 / weightedScale 1 R ∧
      |classRadius R ^ 2 - (weightedScale 1 R ^ 2 / 4 - 7 / 2)| ≤ 300 / weightedScale 1 R := by
  refine ⟨86, by norm_num, fun R hR ↦ ?_⟩
  have h4 := weightedScale_pow_four 1 R
  have hL0 := weightedScale_nonneg 1 R
  have hb : (0 : ℝ) ≤ weightedQuadratic 1 := (weightedQuadratic_pos 1).le
  have hc : (0 : ℝ) < weightedQuartic 1 := weightedQuartic_pos 1
  have hR0 : 0 < R := by omega
  have hbval : weightedQuadratic 1 = 7 / 24 := by unfold weightedQuadratic; norm_num
  have hcval : weightedQuartic 1 = 1 / 192 := by unfold weightedQuartic; norm_num
  unfold classRadius
  set L := weightedScale 1 R with hLdef
  set ρ := weightedRadius 1 R with hρdef
  rw [hcval] at h4
  have hL4 : L ^ 4 = 48 * (R : ℝ) := by linarith
  have hRr : (86 : ℝ) ≤ R := by exact_mod_cast hR
  have hL8 : 8 ≤ L := by
    by_contra hlt
    have hlt' : L < 8 := not_le.mp hlt
    have h84 : L ^ 4 < 8 ^ 4 := pow_lt_pow_left₀ hlt' hL0 (by norm_num)
    norm_num at h84
    linarith
  have hLpos : 0 < L := by linarith
  have hLne : L ≠ 0 := hLpos.ne'
  set x := L - 7 / L with hxdef
  have h7 : 7 / L ≤ L / 2 := by
    rw [div_le_iff₀ hLpos]
    nlinarith
  have h7' : 0 ≤ 7 / L := div_nonneg (by norm_num) hLpos.le
  have hx2 : L / 2 ≤ x := by rw [hxdef]; linarith
  have hxL : x ≤ L := by rw [hxdef]; linarith
  have hxpos : 0 < x := by linarith
  have hM : quarticMean (weightedQuadratic 1) (weightedQuartic 1) x - R =
      L / 2 - 49 / 24 - 7 / (2 * L) + 2401 / (48 * L ^ 4) := by
    rw [hbval, hcval, show (R : ℝ) = L ^ 4 / 48 by linarith, hxdef]
    unfold quarticMean
    field_simp
    ring
  have hMabs : |quarticMean (weightedQuadratic 1) (weightedQuartic 1) x - R| ≤ L := by
    rw [hM, abs_le]
    have t1 : 7 / (2 * L) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have t1' : 0 ≤ 7 / (2 * L) := div_nonneg (by norm_num) (by positivity)
    have t2 : 2401 / (48 * L ^ 4) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have t2' : 0 ≤ 2401 / (48 * L ^ 4) := div_nonneg (by norm_num) (by positivity)
    constructor <;> linarith
  have hδ : |x - ρ| ≤ |quarticMean (weightedQuadratic 1) (weightedQuartic 1) x - R| /
      (4 * weightedQuartic 1 * x ^ 3) := abs_sub_quarticRadius_le hb hc hR0 hxpos
  have hDpos : 0 < 4 * weightedQuartic 1 * x ^ 3 := mul_pos (mul_pos four_pos hc) (pow_pos hxpos 3)
  have hden : L ^ 3 / 384 ≤ 4 * weightedQuartic 1 * x ^ 3 := by
    rw [hcval]
    have : (L / 2) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hx2 3
    linarith
  have hδ' : |x - ρ| ≤ 384 / L ^ 2 := by
    have e1 : |x - ρ| * (4 * weightedQuartic 1 * x ^ 3) ≤ L :=
      ((le_div_iff₀ hDpos).mp hδ).trans hMabs
    have e2 : |x - ρ| * (L ^ 3 / 384) ≤ |x - ρ| * (4 * weightedQuartic 1 * x ^ 3) :=
      mul_le_mul_of_nonneg_left hden (abs_nonneg _)
    have e3 : |x - ρ| * L ^ 2 * L ≤ 384 * L := by linarith
    have e4 : |x - ρ| * L ^ 2 ≤ 384 := le_of_mul_le_mul_right e3 hLpos
    exact (le_div_iff₀ (by positivity)).mpr e4
  have hq : 384 / L ^ 2 ≤ 48 / L := by
    rw [div_le_div_iff₀ (by positivity) hLpos]
    nlinarith
  have h48 : |x - ρ| ≤ 48 / L := hδ'.trans hq
  have h6 : 48 / L ≤ 6 := by rw [div_le_iff₀ hLpos]; linarith
  have hρx := abs_le.mp h48
  refine ⟨hL8, ?_, ?_, ?_⟩
  · linarith [hρx.1]
  · have hρlo : L - 7 / L - 48 / L ≤ ρ := by
      have e := hρx.2
      rw [hxdef] at e
      linarith
    have hρhi : ρ ≤ L - 7 / L + 48 / L := by
      have e := hρx.1
      rw [hxdef] at e
      linarith
    have e1 : 7 / L + 48 / L ≤ 2 * (28 / L) := by
      rw [← add_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by norm_num) hLpos.le
    have e2 : 48 / L ≤ 2 * (28 / L) + 7 / L := by
      rw [← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hLpos.le
    rw [abs_le]
    constructor <;> linarith
  · have hid : (ρ / 2) ^ 2 - (L ^ 2 / 4 - 7 / 2) =
        (49 / L ^ 2 + 2 * (x * (ρ - x)) + (ρ - x) ^ 2) / 4 := by
      rw [hxdef]
      field_simp
      ring
    rw [hid]
    have hxe : |x * (ρ - x)| ≤ 384 / L := by
      rw [abs_mul, abs_of_pos hxpos, abs_sub_comm]
      calc x * |x - ρ| ≤ L * (384 / L ^ 2) := mul_le_mul hxL hδ' (abs_nonneg _) hLpos.le
        _ = 384 / L := by field_simp <;> ring
    have hee : (ρ - x) ^ 2 ≤ 288 / L := by
      have hsq : (ρ - x) ^ 2 = |x - ρ| * |x - ρ| := by
        rw [sq, ← abs_mul_abs_self (ρ - x), abs_sub_comm]
      rw [hsq]
      calc |x - ρ| * |x - ρ| ≤ 6 * (48 / L) :=
            mul_le_mul (h48.trans h6) h48 (abs_nonneg _) (by norm_num)
        _ = 288 / L := by ring
    have h49 : 49 / L ^ 2 ≤ 7 / L := by
      rw [div_le_div_iff₀ (by positivity) hLpos]
      nlinarith
    have h49' : 0 ≤ 49 / L ^ 2 := div_nonneg (by norm_num) (by positivity)
    have hee' : 0 ≤ (ρ - x) ^ 2 := sq_nonneg _
    have hxe' := abs_le.mp hxe
    have hup : 49 / L ^ 2 + 2 * (x * (ρ - x)) + (ρ - x) ^ 2 ≤ 7 / L + 2 * (384 / L) + 288 / L := by
      linarith [hxe'.2]
    have hlo : -(2 * (384 / L)) ≤ 49 / L ^ 2 + 2 * (x * (ρ - x)) + (ρ - x) ^ 2 := by
      linarith [hxe'.1]
    have hv1 : 7 / L + 2 * (384 / L) + 288 / L = 1063 / L := by ring
    have hv2 : 2 * (384 / L) = 768 / L := by ring
    have hv3 : 768 / L ≤ 1063 / L := div_le_div_of_nonneg_right (by norm_num) hLpos.le
    have habs : |49 / L ^ 2 + 2 * (x * (ρ - x)) + (ρ - x) ^ 2| ≤ 1063 / L := by
      rw [abs_le]
      constructor <;> linarith
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc |49 / L ^ 2 + 2 * (x * (ρ - x)) + (ρ - x) ^ 2| / 4 ≤ 1063 / L / 4 :=
          div_le_div_of_nonneg_right habs (by norm_num)
      _ = (1063 / 4) / L := by ring
      _ ≤ 300 / L := div_le_div_of_nonneg_right (by norm_num) hLpos.le

end SymmetricSubgroupAsymptotics
