module

public import SymmetricSubgroupAsymptotics.Analysis.SaddleKernelComplex

@[expose] public section

/-!
# The saddle of `exp(x/2 + b x² + c x⁴)`

For `b ≥ 0` and `c ≥ 0`, the coefficient of `x^r` in `exp(x/2 + b x² + c x⁴)` is estimated on
the circle of radius `ρ`, where `ρ` is the unique positive solution of
`ρ/2 + 2bρ² + 4cρ⁴ = r` (`quarticRadius`). This file defines the saddle, the loss and phase on
the circle, and the real kernel, as `Analysis.Saddle` and `Analysis.SaddleKernel` do for
`b = 1/6` and `c = 1/384`. The kernel's amplitude `d` covers the factor `(1 + κz)^ε` of the
parity coefficient: `d = κρ/(1 + κρ)` when `ε = 1`.
-/

set_option autoImplicit false
noncomputable section

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-- `P(x) = x/2 + b x² + c x⁴`. -/
def quarticPolynomial (b c x : ℝ) : ℝ := x / 2 + b * x ^ 2 + c * x ^ 4

/-- `x P'(x)`. -/
def quarticMean (b c x : ℝ) : ℝ := x / 2 + 2 * b * x ^ 2 + 4 * c * x ^ 4

/-- `x (x P'(x))'`. -/
def quarticVariance (b c x : ℝ) : ℝ := x / 2 + 4 * b * x ^ 2 + 16 * c * x ^ 4

/-- The unique positive solution of `quarticMean b c ρ = r` for `r > 0`. -/
def quarticRadius (b c : ℝ) (r : ℕ) : ℝ :=
  sInf {x : ℝ | 0 ≤ x ∧ (r : ℝ) ≤ quarticMean b c x}

/-- `P` at a complex argument. -/
def quarticComplexPolynomial (b c : ℝ) (z : ℂ) : ℂ := z / 2 + (b : ℂ) * z ^ 2 + (c : ℂ) * z ^ 4

/-- The loss `P(ρ) - Re P(ρ e^{iθ})`. -/
def quarticDecay (b c ρ θ : ℝ) : ℝ :=
  (ρ / 2) * (1 - Real.cos θ) + (b * ρ ^ 2) * (1 - Real.cos (2 * θ)) +
    (c * ρ ^ 4) * (1 - Real.cos (4 * θ))

/-- The phase `Im P(ρ e^{iθ}) - θ ρ P'(ρ)`. -/
def quarticPhase (b c ρ θ : ℝ) : ℝ :=
  (ρ / 2) * (Real.sin θ - θ) + (b * ρ ^ 2) * (Real.sin (2 * θ) - 2 * θ) +
    (c * ρ ^ 4) * (Real.sin (4 * θ) - 4 * θ)

/-- The normalized real kernel on the circle, with amplitude `d`. -/
def quarticRealKernel (b c ρ d θ : ℝ) : ℝ :=
  Real.exp (-quarticDecay b c ρ θ) *
    ((1 - d + d * Real.cos θ) * Real.cos (quarticPhase b c ρ θ) -
      d * Real.sin θ * Real.sin (quarticPhase b c ρ θ))

/-- The comparison Gaussian. -/
def quarticGaussian (b c ρ θ : ℝ) : ℝ :=
  Real.exp (-(quarticVariance b c ρ) * θ ^ 2 / 2)

/-- The integral whose distance from one is the relative saddle error. -/
def normalizedQuarticIntegral (b c ρ d : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi * quarticVariance b c ρ) / (2 * Real.pi) *
    ∫ θ in (-Real.pi)..Real.pi, quarticRealKernel b c ρ d θ

variable {b c : ℝ}

/-! ### The saddle radius -/

@[simp] theorem quarticMean_zero : quarticMean b c 0 = 0 := by
  simp [quarticMean]

theorem continuous_quarticMean : Continuous (quarticMean b c) := by
  unfold quarticMean
  fun_prop

theorem quarticMean_strictMonoOn (hb : 0 ≤ b) (hc : 0 ≤ c) :
    StrictMonoOn (quarticMean b c) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx' : 0 ≤ x := hx
  have h₂ : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx' hxy.le 2
  have h₄ : x ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ hx' hxy.le 4
  have h2 := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2 * b)
  have h4 := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 4 * c)
  dsimp [quarticMean]
  linarith

theorem exists_positive_quarticRoot (hb : 0 ≤ b) (hc : 0 ≤ c) (r : ℕ) (hr : 0 < r) :
    ∃ x : ℝ, 0 < x ∧ quarticMean b c x = (r : ℝ) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hbound : (r : ℝ) ≤ quarticMean b c (2 * r) := by
    unfold quarticMean
    have : 0 ≤ 2 * b * (2 * (r : ℝ)) ^ 2 + 4 * c * (2 * (r : ℝ)) ^ 4 := by positivity
    linarith
  obtain ⟨x, hx, heq⟩ := intermediate_value_Icc
    (show (0 : ℝ) ≤ 2 * r by positivity)
    continuous_quarticMean.continuousOn
    (show (r : ℝ) ∈ Set.Icc (quarticMean b c 0) (quarticMean b c (2 * r)) by
      exact ⟨by simp [hr'.le], hbound⟩)
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, heq⟩
  intro hz
  subst x
  simp only [quarticMean_zero] at heq
  linarith

theorem quarticRadius_eq_of_pos_root (hb : 0 ≤ b) (hc : 0 ≤ c) (r : ℕ) {x : ℝ} (hx : 0 < x)
    (heq : quarticMean b c x = (r : ℝ)) : quarticRadius b c r = x := by
  unfold quarticRadius
  apply IsLeast.csInf_eq
  refine ⟨⟨hx.le, heq.ge⟩, ?_⟩
  intro y hy
  by_contra hxy
  have hlt := quarticMean_strictMonoOn hb hc hy.1 hx.le (lt_of_not_ge hxy)
  linarith [hy.2]

theorem quarticRadius_pos (hb : 0 ≤ b) (hc : 0 ≤ c) (r : ℕ) (hr : 0 < r) :
    0 < quarticRadius b c r := by
  obtain ⟨x, hx, heq⟩ := exists_positive_quarticRoot hb hc r hr
  rw [quarticRadius_eq_of_pos_root hb hc r hx heq]
  exact hx

theorem quarticMean_quarticRadius (hb : 0 ≤ b) (hc : 0 ≤ c) (r : ℕ) (hr : 0 < r) :
    quarticMean b c (quarticRadius b c r) = (r : ℝ) := by
  obtain ⟨x, hx, heq⟩ := exists_positive_quarticRoot hb hc r hr
  rw [quarticRadius_eq_of_pos_root hb hc r hx heq]
  exact heq

theorem quarticVariance_pos (hb : 0 ≤ b) (hc : 0 ≤ c) {x : ℝ} (hx : 0 < x) :
    0 < quarticVariance b c x := by
  unfold quarticVariance
  positivity

/-- At the root, the variance lies between the mean and four times the mean. -/
theorem quarticVariance_bounds (hb : 0 ≤ b) (hc : 0 ≤ c) (r : ℕ) (hr : 0 < r) :
    (r : ℝ) ≤ quarticVariance b c (quarticRadius b c r) ∧
      quarticVariance b c (quarticRadius b c r) ≤ 4 * r := by
  have hpos := (quarticRadius_pos hb hc r hr).le
  have heq := quarticMean_quarticRadius hb hc r hr
  set ρ := quarticRadius b c r
  unfold quarticMean at heq
  unfold quarticVariance
  have h2 : 0 ≤ b * ρ ^ 2 := by positivity
  have h4 : 0 ≤ c * ρ ^ 4 := by positivity
  constructor <;> nlinarith

/-- Past rank `K = 1/2 + 2b + 4c`, the radius is at least one and `ρ⁴ ≥ r/K`. -/
theorem quarticRadius_pow_four_lower (hb : 0 ≤ b) (hc : 0 ≤ c) (r : ℕ)
    (hr : 1 / 2 + 2 * b + 4 * c ≤ (r : ℝ)) :
    1 ≤ quarticRadius b c r ∧
      (r : ℝ) ≤ (1 / 2 + 2 * b + 4 * c) * quarticRadius b c r ^ 4 := by
  have hr0 : 0 < r := by
    have : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) hr
    exact_mod_cast this
  have hpos := quarticRadius_pos hb hc r hr0
  have heq := quarticMean_quarticRadius hb hc r hr0
  set ρ := quarticRadius b c r
  have h1 : 1 ≤ ρ := by
    by_contra h
    have hlt : ρ < 1 := lt_of_not_ge h
    have hm := quarticMean_strictMonoOn hb hc hpos.le (show (0 : ℝ) ≤ 1 by norm_num) hlt
    rw [heq] at hm
    have : quarticMean b c 1 = 1 / 2 + 2 * b + 4 * c := by unfold quarticMean; ring
    linarith
  refine ⟨h1, ?_⟩
  have hp2 : ρ ≤ ρ ^ 4 := by nlinarith [sq_nonneg ρ, mul_le_mul h1 h1 zero_le_one hpos.le]
  have hp3 : ρ ^ 2 ≤ ρ ^ 4 := by nlinarith [sq_nonneg ρ]
  rw [← heq]
  unfold quarticMean
  have := mul_le_mul_of_nonneg_left hp3 (by positivity : 0 ≤ 2 * b)
  nlinarith

/-! ### The kernel -/

theorem quarticDecay_nonneg (hb : 0 ≤ b) (hc : 0 ≤ c) {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) :
    0 ≤ quarticDecay b c ρ θ := by
  unfold quarticDecay
  have h1 := sub_nonneg.mpr (Real.cos_le_one θ)
  have h2 := sub_nonneg.mpr (Real.cos_le_one (2 * θ))
  have h4 := sub_nonneg.mpr (Real.cos_le_one (4 * θ))
  positivity

theorem continuous_quarticRealKernel (ρ d : ℝ) : Continuous (quarticRealKernel b c ρ d) := by
  unfold quarticRealKernel quarticDecay quarticPhase
  fun_prop

theorem continuous_quarticGaussian (ρ : ℝ) : Continuous (quarticGaussian b c ρ) := by
  unfold quarticGaussian
  fun_prop

theorem quarticComplexPolynomial_circle_re (ρ θ : ℝ) :
    (quarticComplexPolynomial b c (circleMap 0 ρ θ)).re =
      quarticPolynomial b c ρ - quarticDecay b c ρ θ := by
  simp [quarticComplexPolynomial, circleMap_zero_pow, circleMap_zero_re,
    quarticPolynomial, quarticDecay]
  ring

theorem quarticComplexPolynomial_circle_im (ρ θ : ℝ) :
    (quarticComplexPolynomial b c (circleMap 0 ρ θ)).im =
      quarticPhase b c ρ θ + quarticMean b c ρ * θ := by
  simp [quarticComplexPolynomial, circleMap_zero_pow, circleMap_zero_im,
    quarticPhase, quarticMean]
  ring

theorem quartic_centered_exponential (ρ θ : ℝ) :
    Complex.exp (quarticComplexPolynomial b c (circleMap 0 ρ θ)) *
      Complex.exp (-(quarticMean b c ρ : ℂ) * (θ : ℂ) * Complex.I) =
    ((Real.exp (quarticPolynomial b c ρ) * Real.exp (-quarticDecay b c ρ θ) : ℝ) : ℂ) *
      ((Real.cos (quarticPhase b c ρ θ) : ℂ) +
        (Real.sin (quarticPhase b c ρ θ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]
  have he : quarticComplexPolynomial b c (circleMap 0 ρ θ) +
      -(quarticMean b c ρ : ℂ) * (θ : ℂ) * Complex.I =
      ((quarticPolynomial b c ρ - quarticDecay b c ρ θ : ℝ) : ℂ) +
        (quarticPhase b c ρ θ : ℂ) * Complex.I := by
    apply Complex.ext <;>
      simp [quarticComplexPolynomial_circle_re, quarticComplexPolynomial_circle_im]
  rw [he, Complex.exp_add_mul_I]
  rw [← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    sub_eq_add_neg, Real.exp_add]

/-- The real part of the integrand, with the factor `(1 + κz)^ε` normalized at `z = ρ`. -/
theorem quartic_integrand_re (ρ θ κ : ℝ) (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ) (ε : ℕ) (hε : ε ≤ 1) :
    ((1 + (κ : ℂ) * circleMap 0 ρ θ) ^ ε *
      Complex.exp (quarticComplexPolynomial b c (circleMap 0 ρ θ)) *
      Complex.exp (-(quarticMean b c ρ : ℂ) * (θ : ℂ) * Complex.I)).re =
    (1 + κ * ρ) ^ ε * Real.exp (quarticPolynomial b c ρ) *
      quarticRealKernel b c ρ (if ε = 0 then 0 else κ * ρ / (1 + κ * ρ)) θ := by
  rw [mul_assoc, quartic_centered_exponential]
  have hden : (1 : ℝ) + κ * ρ ≠ 0 := by positivity
  have hcases : ε = 0 ∨ ε = 1 := by omega
  rcases hcases with rfl | rfl
  · simp only [pow_zero, one_mul, if_true,
      quarticRealKernel, sub_zero, zero_mul, add_zero,
      Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_add]
    ring
  · norm_num only [pow_one, Nat.one_ne_zero, if_false,
      quarticRealKernel, Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im,
      circleMap_zero_re, circleMap_zero_im, mul_zero, mul_one, zero_mul, zero_add,
      add_zero, sub_zero, zero_sub]
    field_simp
    ring

end SymmetricSubgroupAsymptotics.OrderMoments
