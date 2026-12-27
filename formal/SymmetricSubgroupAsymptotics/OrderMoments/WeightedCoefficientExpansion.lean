module

public import SymmetricSubgroupAsymptotics.OrderMoments.QuarticSaddleExpansion
public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedCoefficientSaddle

@[expose] public section

/-!
# The logarithm of the weighted parity coefficient

Let `L = L_s(r) = (r/(4c_s))^{1/4} = (96r/2^s)^{1/4}`. Then
`log(C_r(s) + ε κ_s C_{r-1}(s)) = ε log(κ_s L) + L/2 + b_s L² + r/4 - r log L - b_s²/(8c_s)
  - log(8πr)/2 + O(1/L)` (`weightedParityCoefficient_log_expansion`).
It combines the saddle formula of `WeightedCoefficientSaddle` with the estimates of
`QuarticSaddleExpansion` and `QuarticSaddleIntegral`.
-/

set_option autoImplicit false
noncomputable section

open Filter

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-- `L_s(r) = (r/(4c_s))^{1/4} = (96r/2^s)^{1/4}`. -/
def weightedScale (s r : ℕ) : ℝ := ((r : ℝ) / (4 * weightedQuartic s)) ^ (1 / 4 : ℝ)

theorem weightedScale_nonneg (s r : ℕ) : 0 ≤ weightedScale s r := by
  have := weightedQuartic_pos s
  unfold weightedScale
  positivity

theorem weightedScale_pow_four (s r : ℕ) :
    4 * weightedQuartic s * weightedScale s r ^ 4 = r := by
  have hc := weightedQuartic_pos s
  unfold weightedScale
  rw [← Real.rpow_mul_natCast (by positivity) (1 / 4 : ℝ) 4]
  norm_num
  field_simp

theorem weightedScale_tendsto_atTop (s : ℕ) : Tendsto (weightedScale s) atTop atTop := by
  have hc := weightedQuartic_pos s
  unfold weightedScale
  exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity))

/-- The main term of `log(C_r(s) + ε κ_s C_{r-1}(s))`. -/
def weightedLogMain (s ε r : ℕ) : ℝ :=
  ε * Real.log (weightedShift s * weightedScale s r) + weightedScale s r / 2 +
    weightedQuadratic s * weightedScale s r ^ 2 + r / 4 - r * Real.log (weightedScale s r) -
    weightedQuadratic s ^ 2 / (8 * weightedQuartic s) - Real.log (8 * Real.pi * r) / 2

/-- `log(C_r(s) + ε κ_s C_{r-1}(s)) = weightedLogMain s ε r + O(1/L_s(r))`. -/
theorem weightedParityCoefficient_log_expansion (s ε : ℕ) (hε : ε ≤ 1) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
      |Real.log (weightedParityCoefficient s ε r) - weightedLogMain s ε r| ≤
        K / weightedScale s r := by
  set b := weightedQuadratic s with hbdef
  set c := weightedQuartic s with hcdef
  set κ := weightedShift s with hκdef
  have hb : 0 < b := weightedQuadratic_pos s
  have hc : 0 < c := weightedQuartic_pos s
  have hκ : 0 < κ := weightedShift_pos s
  obtain ⟨C₀, hC₀, N₀, hN₀, hI⟩ := normalizedQuarticIntegral_rank_error hb.le hc.le
  set R := quarticRadiusConstant b c
  set E := quarticExponentConstant b c
  set B := R + 1 / κ
  have hR : 0 ≤ R := by
    have : 0 ≤ quarticDefectConstant b c := by unfold quarticDefectConstant; positivity
    simp only [R, quarticRadiusConstant]
    positivity
  have hB : 0 ≤ B := by simp only [B]; positivity
  have hLt := weightedScale_tendsto_atTop s
  have hL2t : Tendsto (fun r ↦ 4 * c * weightedScale s r ^ 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp hLt).const_mul_atTop (by positivity)
  have hL2t' : Tendsto (fun r ↦ 8 * c * weightedScale s r ^ 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp hLt).const_mul_atTop (by positivity)
  have hthr : ∀ᶠ r : ℕ in atTop, N₀ ≤ r ∧ 1 ≤ weightedScale s r ∧
      b ≤ 4 * c * weightedScale s r ^ 2 ∧ 3 / 2 + 4 * b ≤ 8 * c * weightedScale s r ^ 2 ∧
      2 * B ≤ weightedScale s r ∧ 2 * C₀ ≤ (r : ℝ) := by
    filter_upwards [eventually_ge_atTop N₀, hLt.eventually_ge_atTop 1,
      hL2t.eventually_ge_atTop b, hL2t'.eventually_ge_atTop (3 / 2 + 4 * b),
      hLt.eventually_ge_atTop (2 * B),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * C₀)] with r h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hthr
  refine ⟨2 * B + E + ((3 / 2 + 4 * b) / (8 * c)) / 2 + C₀ / (2 * c), N, ?_⟩
  intro r hr
  obtain ⟨hrN₀, hL1, hLb, hLv, hLB, hrC⟩ := hN r hr
  set L := weightedScale s r with hLdef
  have hL4 : 4 * c * L ^ 4 = r := weightedScale_pow_four s r
  have hLpos : 0 < L := by linarith
  have hrpos : 0 < r := lt_of_lt_of_le (by omega) hrN₀
  have hrreal : (0 : ℝ) < r := by exact_mod_cast hrpos
  set ρ := weightedRadius s r with hρdef
  have hρρ : ρ = quarticRadius b c r := rfl
  have hρpos : 0 < ρ := quarticRadius_pos hb.le hc.le r hrpos
  set d := weightedAmplitude s ε ρ
  have hd := weightedAmplitude_mem s ε hρpos.le
  set I := normalizedQuarticIntegral b c ρ d with hIdef
  have hIb : |I - 1| ≤ C₀ / r := hI r hrN₀ d hd.1 hd.2
  have hI12 : |I - 1| ≤ 1 / 2 :=
    hIb.trans ((div_le_iff₀ hrreal).mpr (by linarith))
  have hIpos : 0 < I := by linarith [(abs_le.mp hI12).1]
  have hV : 0 < quarticVariance b c ρ := quarticVariance_pos hb.le hc.le hρpos
  have heq := weightedParityCoefficient_eq_saddle s ε r hε hrpos
  -- the logarithm of the saddle formula
  have h1 : (1 + κ * ρ) ^ ε ≠ 0 := by positivity
  have h2 : Real.exp (quarticPolynomial b c ρ) ≠ 0 := (Real.exp_pos _).ne'
  have h3 : ρ ^ r ≠ 0 := by positivity
  have h4 : Real.sqrt (2 * Real.pi * quarticVariance b c ρ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have h5 : (1 + κ * ρ) ^ ε * Real.exp (quarticPolynomial b c ρ) ≠ 0 := mul_ne_zero h1 h2
  have h6 : ρ ^ r * Real.sqrt (2 * Real.pi * quarticVariance b c ρ) ≠ 0 := mul_ne_zero h3 h4
  have h7 : (1 + κ * ρ) ^ ε * Real.exp (quarticPolynomial b c ρ) /
      (ρ ^ r * Real.sqrt (2 * Real.pi * quarticVariance b c ρ)) ≠ 0 := div_ne_zero h5 h6
  have hlog : Real.log (weightedParityCoefficient s ε r : ℝ) =
      ε * Real.log (1 + κ * ρ) + quarticPolynomial b c ρ - r * Real.log ρ -
        Real.log (2 * Real.pi * quarticVariance b c ρ) / 2 + Real.log I := by
    rw [heq, Real.log_mul h7 hIpos.ne', Real.log_div h5 h6, Real.log_mul h1 h2,
      Real.log_mul h3 h4, Real.log_pow, Real.log_exp, Real.log_pow,
      Real.log_sqrt (by positivity)]
    ring
  -- the four errors
  have hexp := quartic_saddle_exponent_bound hb.le hc r hrpos hL4 hL1 hLb
  have hvar := quartic_saddle_variance_bound hb.le hc r hrpos hL4 hL1 hLv
  have hrad := quartic_saddle_radius_bound hb.le hc r hrpos hL4 hL1 hLb
  rw [← hρρ] at hexp hvar hrad
  have hpar : |Real.log (1 + κ * ρ) - Real.log (κ * L)| ≤ 2 * B / L := by
    set t := (1 + κ * ρ) / (κ * L) - 1 with htdef
    have ht : t = (ρ - L) / L + 1 / (κ * L) := by
      rw [htdef]
      field_simp
      ring
    have htB : |t| ≤ B / L := by
      rw [ht]
      have hRL : |ρ - L| / L ≤ R / L := by
        calc |ρ - L| / L ≤ (R / L) / L := div_le_div_of_nonneg_right hrad hLpos.le
          _ = R / L ^ 2 := by field_simp
          _ ≤ R / L := div_le_div_of_nonneg_left hR hLpos (le_self_pow₀ hL1 (by norm_num))
      have hκL : 1 / (κ * L) = (1 / κ) / L := by field_simp
      calc |(ρ - L) / L + 1 / (κ * L)| ≤ |(ρ - L) / L| + |1 / (κ * L)| := abs_add_le _ _
        _ = |ρ - L| / L + (1 / κ) / L := by
          rw [abs_div, abs_of_pos hLpos, hκL, abs_of_pos (show 0 < 1 / κ / L by positivity)]
        _ ≤ R / L + (1 / κ) / L := by linarith
        _ = B / L := by simp only [B]; ring
    have htB' : |t| ≤ 1 / 2 := htB.trans (by rw [div_le_iff₀ hLpos]; linarith)
    have hy : 1 / 2 ≤ 1 + t := by linarith [(abs_le.mp htB').1]
    have hlog1 := abs_log_le_two_mul_abs_sub_one hy
    rw [show 1 + t - 1 = t by ring] at hlog1
    have hsplit : Real.log (1 + κ * ρ) - Real.log (κ * L) = Real.log (1 + t) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      rw [htdef]
      ring
    rw [hsplit]
    calc |Real.log (1 + t)| ≤ 2 * |t| := hlog1
      _ ≤ 2 * (B / L) := by linarith
      _ = 2 * B / L := by ring
  have hparε : |(ε : ℝ) * (Real.log (1 + κ * ρ) - Real.log (κ * L))| ≤ 2 * B / L := by
    rw [abs_mul, Nat.abs_cast]
    have hε' : (ε : ℝ) ≤ 1 := by exact_mod_cast hε
    calc (ε : ℝ) * |Real.log (1 + κ * ρ) - Real.log (κ * L)| ≤
          1 * |Real.log (1 + κ * ρ) - Real.log (κ * L)| :=
        mul_le_mul_of_nonneg_right hε' (abs_nonneg _)
      _ ≤ 2 * B / L := by linarith
  have hlogI : |Real.log I| ≤ (C₀ / (2 * c)) / L := by
    have h := abs_log_le_two_mul_abs_sub_one (y := I) (by linarith [(abs_le.mp hI12).1])
    calc |Real.log I| ≤ 2 * |I - 1| := h
      _ ≤ 2 * (C₀ / r) := by linarith
      _ = (C₀ / (2 * c)) / L ^ 4 := by
        rw [← hL4]
        field_simp
        ring
      _ ≤ (C₀ / (2 * c)) / L :=
        div_le_div_of_nonneg_left (by positivity) hLpos (le_self_pow₀ hL1 (by norm_num))
  -- assembly
  have hdecomp : Real.log (weightedParityCoefficient s ε r : ℝ) - weightedLogMain s ε r =
      (ε : ℝ) * (Real.log (1 + κ * ρ) - Real.log (κ * L)) +
        (quarticPolynomial b c ρ - r * Real.log ρ -
          (L / 2 + b * L ^ 2 + r / 4 - r * Real.log L - b ^ 2 / (8 * c))) -
        (Real.log (2 * Real.pi * quarticVariance b c ρ) - Real.log (8 * Real.pi * r)) / 2 +
        Real.log I := by
    rw [hlog]
    simp only [weightedLogMain, ← hbdef, ← hcdef, ← hκdef, ← hLdef]
    ring
  rw [hdecomp]
  have hsum : (2 * B + E + ((3 / 2 + 4 * b) / (8 * c)) / 2 + C₀ / (2 * c)) / L =
      2 * B / L + E / L + (((3 / 2 + 4 * b) / (8 * c)) / L) / 2 + (C₀ / (2 * c)) / L := by
    field_simp
  rw [hsum]
  have t1 := abs_add_le ((ε : ℝ) * (Real.log (1 + κ * ρ) - Real.log (κ * L)) +
    (quarticPolynomial b c ρ - r * Real.log ρ -
      (L / 2 + b * L ^ 2 + r / 4 - r * Real.log L - b ^ 2 / (8 * c))) -
    (Real.log (2 * Real.pi * quarticVariance b c ρ) - Real.log (8 * Real.pi * r)) / 2)
    (Real.log I)
  have t2 := abs_sub ((ε : ℝ) * (Real.log (1 + κ * ρ) - Real.log (κ * L)) +
    (quarticPolynomial b c ρ - r * Real.log ρ -
      (L / 2 + b * L ^ 2 + r / 4 - r * Real.log L - b ^ 2 / (8 * c))))
    ((Real.log (2 * Real.pi * quarticVariance b c ρ) - Real.log (8 * Real.pi * r)) / 2)
  have t3 := abs_add_le ((ε : ℝ) * (Real.log (1 + κ * ρ) - Real.log (κ * L)))
    (quarticPolynomial b c ρ - r * Real.log ρ -
      (L / 2 + b * L ^ 2 + r / 4 - r * Real.log L - b ^ 2 / (8 * c)))
  have t4 : |(Real.log (2 * Real.pi * quarticVariance b c ρ) - Real.log (8 * Real.pi * r)) / 2| ≤
      (((3 / 2 + 4 * b) / (8 * c)) / L) / 2 := by
    rw [abs_div, abs_two]
    linarith
  linarith

end SymmetricSubgroupAsymptotics.OrderMoments
