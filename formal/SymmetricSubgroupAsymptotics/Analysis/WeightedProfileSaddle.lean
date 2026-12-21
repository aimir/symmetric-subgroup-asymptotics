module

public import SymmetricSubgroupAsymptotics.Analysis.CoefficientIntegral
public import SymmetricSubgroupAsymptotics.Analysis.SaddleAssembly
public import SymmetricSubgroupAsymptotics.Counting.CriticalProfiles

@[expose] public section

/-!
# Profile sums with complex weights on the orbits

Give every orbit with action `C₂`, `V₄` or `D₈` a complex weight `y₁`, `y₂` or `y₃`. The weighted
profile sum `weightedProfileSum r y₁ y₂ y₃` is the coefficient of `z^r` in
`exp(y₁z/2 + y₂z²/24 + y₃z²/8 + z⁴/384)` (`weightedProfileSum_hasSum`).

Let `Δ(z) = (y₁-1)z/2 + (y₂-1)z²/24 + (y₃-1)z²/8`, and let `ρ` be the saddle point of rank `r`.
If the weights are within `δ` of `1`, Cauchy's formula on the circle `|z| = ρ` gives
`|weightedProfileSum r y₁ y₂ y₃ / c_r - exp(Δ(ρ))| ≤ C |exp(Δ(ρ))| exp(δ²ρ²) δρ²/√r`
(`weightedProfileSum_saddle_error`).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace SymmetricSubgroupAsymptotics

/-- The profile sum with the complex weights `y₁`, `y₂` and `y₃` on the orbits with actions
`C₂`, `V₄` and `D₈`. -/
def weightedProfileSum (r : ℕ) (y₁ y₂ y₃ : ℂ) : ℂ :=
  ∑ p ∈ criticalProfiles r, (p.weight : ℂ) * y₁ ^ p.c2 * y₂ ^ p.v4 * y₃ ^ p.d8

/-- The change of the exponent made by the weights. -/
def weightPerturbation (y₁ y₂ y₃ z : ℂ) : ℂ :=
  (y₁ - 1) * z / 2 + (y₂ - 1) * z ^ 2 / 24 + (y₃ - 1) * z ^ 2 / 8

theorem weightedProfileSum_one (r : ℕ) :
    weightedProfileSum r 1 1 1 = (criticalCoefficient r : ℂ) := by
  have h := criticalProfileSum_eq_criticalCoefficient r
  unfold criticalProfileSum at h
  unfold weightedProfileSum
  simp only [one_pow, mul_one]
  exact_mod_cast h

@[simp] theorem weightPerturbation_one (z : ℂ) : weightPerturbation 1 1 1 z = 0 := by
  simp [weightPerturbation]

private def profileTerm (y₁ y₂ y₃ z : ℂ) (p : CriticalProfile) : ℂ :=
  (y₁ * z / 2) ^ p.c2 / (p.c2.factorial : ℂ) * ((y₂ * z ^ 2 / 24) ^ p.v4 / (p.v4.factorial : ℂ)) *
    ((y₃ * z ^ 2 / 8) ^ p.d8 / (p.d8.factorial : ℂ)) *
      ((z ^ 4 / 384) ^ p.e8 / (p.e8.factorial : ℂ))

private def profileEquiv : CriticalProfile ≃ ((ℕ × ℕ) × ℕ) × ℕ where
  toFun p := (((p.c2, p.v4), p.d8), p.e8)
  invFun t := ⟨t.1.1.1, t.1.1.2, t.1.2, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem hasSum_mul_norm {α β : Type*} {f : α → ℂ} {g : β → ℂ} {s t : ℂ}
    (hf : HasSum f s) (hg : HasSum g t) (hfn : Summable (fun a ↦ ‖f a‖))
    (hgn : Summable (fun b ↦ ‖g b‖)) :
    HasSum (fun x : α × β ↦ f x.1 * g x.2) (s * t) ∧
      Summable (fun x : α × β ↦ ‖f x.1 * g x.2‖) :=
  ⟨hf.mul hg (summable_mul_of_summable_norm hfn hgn), hfn.mul_norm hgn⟩

private theorem exp_hasSum (w : ℂ) :
    HasSum (fun n : ℕ ↦ w ^ n / (n.factorial : ℂ)) (Complex.exp w) ∧
      Summable (fun n : ℕ ↦ ‖w ^ n / (n.factorial : ℂ)‖) :=
  ⟨by simpa only [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp w,
    NormedSpace.norm_expSeries_div_summable w⟩

private theorem profileTerm_hasSum (y₁ y₂ y₃ z : ℂ) :
    HasSum (profileTerm y₁ y₂ y₃ z)
      (Complex.exp (weightPerturbation y₁ y₂ y₃ z + criticalComplexPolynomial z)) := by
  obtain ⟨hA, hAn⟩ := exp_hasSum (y₁ * z / 2)
  obtain ⟨hB, hBn⟩ := exp_hasSum (y₂ * z ^ 2 / 24)
  obtain ⟨hC, hCn⟩ := exp_hasSum (y₃ * z ^ 2 / 8)
  obtain ⟨hD, hDn⟩ := exp_hasSum (z ^ 4 / 384)
  obtain ⟨hAB, hABn⟩ := hasSum_mul_norm hA hB hAn hBn
  obtain ⟨hABC, hABCn⟩ := hasSum_mul_norm hAB hC hABn hCn
  obtain ⟨hABCD, -⟩ := hasSum_mul_norm hABC hD hABCn hDn
  have h := (profileEquiv.hasSum_iff).mpr hABCD
  have hexp : Complex.exp (y₁ * z / 2) * Complex.exp (y₂ * z ^ 2 / 24) *
      Complex.exp (y₃ * z ^ 2 / 8) * Complex.exp (z ^ 4 / 384) =
      Complex.exp (weightPerturbation y₁ y₂ y₃ z + criticalComplexPolynomial z) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    unfold weightPerturbation criticalComplexPolynomial
    ring
  rw [← hexp]
  convert h using 1
  funext p
  rfl

private theorem profileTerm_eq (y₁ y₂ y₃ z : ℂ) (p : CriticalProfile) :
    profileTerm y₁ y₂ y₃ z p = (p.weight : ℂ) * y₁ ^ p.c2 * y₂ ^ p.v4 * y₃ ^ p.d8 * z ^ p.rank := by
  unfold profileTerm CriticalProfile.weight CriticalProfile.rank
  push_cast
  simp only [div_pow, mul_pow, one_div, inv_pow, mul_inv, pow_add, pow_mul]
  ring

private theorem profileTerm_fibre (y₁ y₂ y₃ z : ℂ) (r : ℕ) :
    (∑' p : (fun p : CriticalProfile ↦ p.rank) ⁻¹' {r}, profileTerm y₁ y₂ y₃ z p) =
      weightedProfileSum r y₁ y₂ y₃ * z ^ r := by
  classical
  rw [tsum_subtype]
  have hfinite : (∑' p, ((fun p : CriticalProfile ↦ p.rank) ⁻¹' {r}).indicator
      (profileTerm y₁ y₂ y₃ z) p) =
      ∑ p ∈ criticalProfiles r, ((fun p : CriticalProfile ↦ p.rank) ⁻¹' {r}).indicator
        (profileTerm y₁ y₂ y₃ z) p := by
    apply tsum_eq_sum
    intro p hp
    apply Set.indicator_of_notMem
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact fun h ↦ hp ((mem_criticalProfiles r p).mpr h)
  rw [hfinite, weightedProfileSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hr : p.rank = r := (mem_criticalProfiles r p).mp hp
  rw [Set.indicator_of_mem (by simpa using hr), profileTerm_eq, hr]

/-- The weighted profile sums are the coefficients of an exponential. -/
theorem weightedProfileSum_hasSum (y₁ y₂ y₃ z : ℂ) :
    HasSum (fun r : ℕ ↦ weightedProfileSum r y₁ y₂ y₃ * z ^ r)
      (Complex.exp (weightPerturbation y₁ y₂ y₃ z + criticalComplexPolynomial z)) := by
  have h := (profileTerm_hasSum y₁ y₂ y₃ z).tsum_fiberwise (fun p : CriticalProfile ↦ p.rank)
  simpa only [profileTerm_fibre] using h

/-- Cauchy's formula for the coefficients of an entire function, on the circle of radius
`ρ > 0`, written as an integral over the angle. -/
theorem coefficient_angular_of_hasSum {F : ℂ → ℂ} (hF : Differentiable ℂ F) {a : ℕ → ℂ}
    (ha : ∀ z, HasSum (fun r ↦ a r * z ^ r) (F z)) (r : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    a r * (ρ : ℂ) ^ r = (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi,
        F (circleMap 0 ρ θ) * Complex.exp (-(r : ℂ) * (θ : ℂ) * Complex.I) := by
  have hcauchy : a r = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ z in C(0, ρ), z⁻¹ ^ r * z⁻¹ * F z := by
    let radius : NNReal := ⟨ρ, hρ.le⟩
    have hRadiusVal : (radius : ℝ) = ρ := rfl
    have hRadius : (0 : NNReal) < radius := hρ
    have hC := hF.differentiableOn.hasFPowerSeriesOnBall (R := radius) (c := (0 : ℂ)) hRadius
    have hS : HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
      rw [hasFPowerSeriesAt_iff]
      apply Filter.Eventually.of_forall
      intro z
      simpa only [FormalMultilinearSeries.coeff_ofScalars, zero_add, smul_eq_mul, mul_comm]
        using ha z
    have heq := hS.eq_formalMultilinearSeries hC.hasFPowerSeriesAt
    have h := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p r (fun _ ↦ 1)) heq
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
      cauchyPowerSeries_apply, sub_zero, one_div, mul_assoc, hRadiusVal] using h
  have hangle : (∮ z in C(0, ρ), z⁻¹ ^ r * z⁻¹ * F z) =
      ∫ θ in (-Real.pi)..Real.pi, (circleMap 0 ρ θ * Complex.I) *
        ((circleMap 0 ρ θ)⁻¹ ^ r * (circleMap 0 ρ θ)⁻¹ * F (circleMap 0 ρ θ)) := by
    unfold circleIntegral
    simp only [deriv_circleMap, smul_eq_mul]
    have hp : Function.Periodic (fun θ ↦ (circleMap 0 ρ θ * Complex.I) *
        ((circleMap 0 ρ θ)⁻¹ ^ r * (circleMap 0 ρ θ)⁻¹ * F (circleMap 0 ρ θ))) (2 * Real.pi) := by
      intro θ
      dsimp only
      rw [periodic_circleMap 0 ρ θ]
    have h := hp.intervalIntegral_add_eq 0 (-Real.pi)
    simpa only [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] using h
  rw [hcauchy, hangle]
  rw [mul_assoc, mul_comm _ ((ρ : ℂ) ^ r), ← mul_assoc,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hρ
  have hE : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hphase : Complex.exp (-(r : ℂ) * (θ : ℂ) * Complex.I) =
      (Complex.exp ((θ : ℂ) * Complex.I) ^ r)⁻¹ := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1
    ring
  dsimp only
  rw [hphase]
  simp only [circleMap, zero_add, mul_inv_rev, mul_pow, inv_pow]
  field_simp

/-! ### Pointwise estimates on the saddle circle -/

theorem norm_exp_I_sub_one_sq (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 2 * (1 - Real.cos θ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (Complex.exp ((θ : ℂ) * Complex.I) - 1).re = Real.cos θ - 1 := by
    simp [Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp ((θ : ℂ) * Complex.I) - 1).im = Real.sin θ := by
    simp [Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem norm_exp_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
  rw [mul_comm] at h
  simpa using h

theorem norm_exp_sub_one_le_mul_exp (z : ℂ) : ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z 1
  simpa using h

/-- The change of the perturbation along the circle, in terms of `|e^{iθ}-1|` and
`|e^{2iθ}-1|`. -/
theorem weightPerturbation_circle_sub (y₁ y₂ y₃ : ℂ) (ρ θ : ℝ) :
    weightPerturbation y₁ y₂ y₃ (circleMap 0 ρ θ) - weightPerturbation y₁ y₂ y₃ ρ =
      (y₁ - 1) * (ρ / 2 : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) - 1) +
        ((y₂ - 1) / 24 + (y₃ - 1) / 8) * (ρ : ℂ) ^ 2 *
          (Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1) := by
  have h2 : Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [h2]
  simp only [weightPerturbation, circleMap, zero_add]
  ring

theorem norm_weightPerturbation_circle_sub_le (y₁ y₂ y₃ : ℂ) {δ ρ : ℝ} (hδ : 0 ≤ δ)
    (hρ : 0 ≤ ρ) (h₁ : ‖y₁ - 1‖ ≤ δ) (h₂ : ‖y₂ - 1‖ ≤ δ) (h₃ : ‖y₃ - 1‖ ≤ δ) (θ : ℝ) :
    ‖weightPerturbation y₁ y₂ y₃ (circleMap 0 ρ θ) - weightPerturbation y₁ y₂ y₃ ρ‖ ≤
      δ * (ρ / 2) * ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ +
        δ * (ρ ^ 2 / 6) * ‖Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1‖ := by
  rw [weightPerturbation_circle_sub]
  have hc : ‖(y₂ - 1) / 24 + (y₃ - 1) / 8‖ ≤ δ / 6 := by
    calc ‖(y₂ - 1) / 24 + (y₃ - 1) / 8‖ ≤ ‖(y₂ - 1) / 24‖ + ‖(y₃ - 1) / 8‖ := norm_add_le _ _
      _ = ‖y₂ - 1‖ / 24 + ‖y₃ - 1‖ / 8 := by
          rw [norm_div, norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
      _ ≤ δ / 24 + δ / 8 := by gcongr
      _ = δ / 6 := by ring
  have hρ2 : ‖(ρ / 2 : ℂ)‖ = ρ / 2 := by
    rw [norm_div, Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg hρ]
  have hρsq : ‖(ρ : ℂ) ^ 2‖ = ρ ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ]
  calc _ ≤ ‖(y₁ - 1) * (ρ / 2 : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) - 1)‖ +
        ‖((y₂ - 1) / 24 + (y₃ - 1) / 8) * (ρ : ℂ) ^ 2 *
          (Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1)‖ := norm_add_le _ _
    _ = ‖y₁ - 1‖ * (ρ / 2) * ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ +
        ‖(y₂ - 1) / 24 + (y₃ - 1) / 8‖ * ρ ^ 2 *
          ‖Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, hρ2, hρsq]
    _ ≤ δ * (ρ / 2) * ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ +
        δ / 6 * ρ ^ 2 * ‖Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1‖ := by
        gcongr
    _ = _ := by ring

/-- The change of the perturbation is at most half the decay, plus a constant. -/
theorem norm_weightPerturbation_circle_sub_le_decay (y₁ y₂ y₃ : ℂ) {δ ρ : ℝ} (hδ : 0 ≤ δ)
    (hρ : 0 ≤ ρ) (h₁ : ‖y₁ - 1‖ ≤ δ) (h₂ : ‖y₂ - 1‖ ≤ δ) (h₃ : ‖y₃ - 1‖ ≤ δ) (θ : ℝ) :
    ‖weightPerturbation y₁ y₂ y₃ (circleMap 0 ρ θ) - weightPerturbation y₁ y₂ y₃ ρ‖ ≤
      saddleDecay ρ θ / 2 + δ ^ 2 * (ρ / 2 + ρ ^ 2 / 6) := by
  have h := norm_weightPerturbation_circle_sub_le y₁ y₂ y₃ hδ hρ h₁ h₂ h₃ θ
  have hX := norm_exp_I_sub_one_sq θ
  have hY := norm_exp_I_sub_one_sq (2 * θ)
  set X := ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖
  set Y := ‖Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1‖
  have h4 : 0 ≤ (ρ ^ 4 / 384) * (1 - Real.cos (4 * θ)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))
  have hA : ρ / 4 * X ^ 2 + ρ ^ 2 / 12 * Y ^ 2 ≤ saddleDecay ρ θ := by
    unfold saddleDecay
    rw [hX, hY]
    linarith
  have hsq1 : 0 ≤ ρ / 8 * (X - 2 * δ) ^ 2 := by positivity
  have hsq2 : 0 ≤ ρ ^ 2 / 24 * (Y - 2 * δ) ^ 2 := by positivity
  nlinarith

/-- The change of the perturbation is linear in the angle. -/
theorem norm_weightPerturbation_circle_sub_le_angle (y₁ y₂ y₃ : ℂ) {δ ρ : ℝ} (hδ : 0 ≤ δ)
    (hρ : 0 ≤ ρ) (h₁ : ‖y₁ - 1‖ ≤ δ) (h₂ : ‖y₂ - 1‖ ≤ δ) (h₃ : ‖y₃ - 1‖ ≤ δ) (θ : ℝ) :
    ‖weightPerturbation y₁ y₂ y₃ (circleMap 0 ρ θ) - weightPerturbation y₁ y₂ y₃ ρ‖ ≤
      δ * (ρ / 2 + ρ ^ 2 / 3) * |θ| := by
  have h := norm_weightPerturbation_circle_sub_le y₁ y₂ y₃ hδ hρ h₁ h₂ h₃ θ
  have hX := norm_exp_I_sub_one_le θ
  have hY := norm_exp_I_sub_one_le (2 * θ)
  rw [abs_mul, abs_two] at hY
  have h1 := mul_le_mul_of_nonneg_left hX (show 0 ≤ δ * (ρ / 2) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hY (show 0 ≤ δ * (ρ ^ 2 / 6) by positivity)
  nlinarith

/-- The Gaussian and outer majorant of `|θ| exp(-A(θ)/2)` on `[-π, π]`. -/
def saddleAngleMajorant (r : ℕ) (θ : ℝ) : ℝ :=
  6 / Real.sqrt r * Real.exp (-(r : ℝ) * θ ^ 2 / 32) +
    Real.pi * Real.exp (-saddleRadius r / 32)

theorem abs_mul_exp_neg_decay_le (r : ℕ) (hr : 0 < r) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    |θ| * Real.exp (-saddleDecay (saddleRadius r) θ / 2) ≤ saddleAngleMajorant r θ := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hρ := saddleRadius_pos r hr
  have hsq := Real.sqrt_pos.mpr hrpos
  have h1 : 0 ≤ 6 / Real.sqrt r * Real.exp (-(r : ℝ) * θ ^ 2 / 32) := by positivity
  have h2 : 0 ≤ Real.pi * Real.exp (-saddleRadius r / 32) := by positivity
  unfold saddleAngleMajorant
  by_cases hc : |θ| ≤ Real.pi / 4
  · have hA := saddleDecay_central_lower r hr hc
    have hexp : Real.exp (-saddleDecay (saddleRadius r) θ / 2) ≤
        Real.exp (-(r : ℝ) * θ ^ 2 / 32) * Real.exp (-(r : ℝ) * θ ^ 2 / 32) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hx : |θ| * Real.sqrt r ≤ 6 * Real.exp ((r : ℝ) * θ ^ 2 / 32) := by
      set x := |θ| * Real.sqrt r / 6 with hxdef
      have hx2 : x ^ 2 * 36 / 32 = (r : ℝ) * θ ^ 2 / 32 := by
        rw [hxdef, div_pow, mul_pow, Real.sq_sqrt hrpos.le, sq_abs]
        ring
      have hle : x ≤ Real.exp ((r : ℝ) * θ ^ 2 / 32) := by
        have he := Real.add_one_le_exp (x ^ 2)
        have hmono : Real.exp (x ^ 2) ≤ Real.exp ((r : ℝ) * θ ^ 2 / 32) := by
          apply Real.exp_le_exp.mpr
          rw [← hx2]
          nlinarith [sq_nonneg x]
        nlinarith [sq_nonneg (x - 1 / 2)]
      have : |θ| * Real.sqrt r = 6 * x := by rw [hxdef]; ring
      linarith
    have hθe : |θ| * Real.exp (-(r : ℝ) * θ ^ 2 / 32) ≤ 6 / Real.sqrt r := by
      rw [le_div_iff₀ hsq]
      have hinv : Real.exp (-(r : ℝ) * θ ^ 2 / 32) * Real.exp ((r : ℝ) * θ ^ 2 / 32) = 1 := by
        rw [← Real.exp_add, show -(r : ℝ) * θ ^ 2 / 32 + r * θ ^ 2 / 32 = 0 by ring,
          Real.exp_zero]
      have hpos := Real.exp_pos (-(r : ℝ) * θ ^ 2 / 32)
      nlinarith
    calc |θ| * Real.exp (-saddleDecay (saddleRadius r) θ / 2)
        ≤ |θ| * (Real.exp (-(r : ℝ) * θ ^ 2 / 32) * Real.exp (-(r : ℝ) * θ ^ 2 / 32)) :=
          mul_le_mul_of_nonneg_left hexp (abs_nonneg θ)
      _ = (|θ| * Real.exp (-(r : ℝ) * θ ^ 2 / 32)) * Real.exp (-(r : ℝ) * θ ^ 2 / 32) := by ring
      _ ≤ 6 / Real.sqrt r * Real.exp (-(r : ℝ) * θ ^ 2 / 32) :=
          mul_le_mul_of_nonneg_right hθe (Real.exp_pos _).le
      _ ≤ _ := le_add_of_nonneg_right h2
  · push Not at hc
    have hA := saddleDecay_outer_lower hρ.le hc.le hθ
    have hexp : Real.exp (-saddleDecay (saddleRadius r) θ / 2) ≤
        Real.exp (-saddleRadius r / 32) := Real.exp_le_exp.mpr (by linarith)
    calc |θ| * Real.exp (-saddleDecay (saddleRadius r) θ / 2)
        ≤ Real.pi * Real.exp (-saddleRadius r / 32) :=
          mul_le_mul hθ hexp (Real.exp_pos _).le Real.pi_pos.le
      _ ≤ _ := le_add_of_nonneg_left h1

theorem continuous_saddleAngleMajorant (r : ℕ) : Continuous (saddleAngleMajorant r) := by
  unfold saddleAngleMajorant
  fun_prop

theorem integral_saddleAngleMajorant_le (r : ℕ) (hr : 0 < r) :
    (∫ θ in (-Real.pi)..Real.pi, saddleAngleMajorant r θ) ≤
      72 / r + 2 * Real.pi ^ 2 * Real.exp (-saddleRadius r / 32) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hsq := Real.sqrt_pos.mpr hrpos
  have hab : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hg : Continuous (fun θ : ℝ ↦ Real.exp (-(r : ℝ) * θ ^ 2 / 32)) := by fun_prop
  have hgi : Integrable (fun θ : ℝ ↦ Real.exp (-(r : ℝ) * θ ^ 2 / 32)) := by
    have h := integrable_exp_neg_mul_sq (show 0 < (r : ℝ) / 32 by positivity)
    convert h using 1
    funext θ
    congr 1
    ring
  have hfull : (∫ θ : ℝ, Real.exp (-(r : ℝ) * θ ^ 2 / 32)) = Real.sqrt (Real.pi / (r / 32)) := by
    rw [← integral_gaussian]
    congr 1
    funext θ
    congr 1
    ring
  have hsqrt : Real.sqrt (Real.pi / (r / 32)) ≤ 12 / Real.sqrt r := by
    rw [show Real.pi / ((r : ℝ) / 32) = (32 * Real.pi) / r by rw [div_div_eq_mul_div]; ring,
      Real.sqrt_div (by positivity)]
    apply div_le_div_of_nonneg_right _ hsq.le
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · nlinarith [Real.pi_lt_four]
  have hint : (∫ θ in (-Real.pi)..Real.pi, Real.exp (-(r : ℝ) * θ ^ 2 / 32)) ≤ 12 / Real.sqrt r := by
    rw [intervalIntegral.integral_of_le hab]
    calc _ ≤ ∫ θ : ℝ, Real.exp (-(r : ℝ) * θ ^ 2 / 32) :=
          setIntegral_le_integral hgi (Filter.Eventually.of_forall fun θ ↦ (Real.exp_pos _).le)
      _ ≤ _ := by rw [hfull]; exact hsqrt
  unfold saddleAngleMajorant
  rw [intervalIntegral.integral_add ((hg.const_mul _).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul]
  have hmul : 6 / Real.sqrt r * (12 / Real.sqrt r) = 72 / r := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hrpos.le]
    norm_num
  have h6 := mul_le_mul_of_nonneg_left hint (show 0 ≤ 6 / Real.sqrt r by positivity)
  rw [hmul] at h6
  have hlen : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [hlen]
  nlinarith [Real.exp_pos (-saddleRadius r / 32)]

/-! ### The estimate -/

private theorem one_le_saddleRadius (r : ℕ) (hr : 0 < r) : 1 ≤ saddleRadius r := by
  have hm := saddleMean_saddleRadius r hr
  unfold saddleMean at hm
  have hρ := saddleRadius_pos r hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  by_contra hlt
  push Not at hlt
  have h2 : saddleRadius r ^ 2 < 1 := pow_lt_one₀ hρ.le hlt (by norm_num)
  have h4 : saddleRadius r ^ 4 < 1 := pow_lt_one₀ hρ.le hlt (by norm_num)
  linarith

/-- The coefficient `c_r` is at least `e^{P(ρ)} ρ^{-r} / (8π√r)`, for large `r`. -/
theorem criticalCoefficient_saddle_lower :
    ∃ N : ℕ, 0 < N ∧ ∀ r : ℕ, N ≤ r →
      Real.exp (criticalPolynomial (saddleRadius r)) / (8 * Real.pi * Real.sqrt r) ≤
        (criticalCoefficient r : ℝ) * saddleRadius r ^ r := by
  obtain ⟨C, hC, N, hN, h⟩ := normalizedSaddleIntegral_rank_error
  refine ⟨max N (Nat.ceil (2 * C)), lt_of_lt_of_le (by omega) (le_max_left _ _), ?_⟩
  intro r hr
  have hrN : N ≤ r := (le_max_left _ _).trans hr
  have hrC : (Nat.ceil (2 * C) : ℝ) ≤ r := by exact_mod_cast (le_max_right _ _).trans hr
  have hrpos' : 0 < r := lt_of_lt_of_le (by omega) hrN
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hrpos'
  have h2C : 2 * C ≤ r := (Nat.le_ceil _).trans hrC
  have hn := h r hrN 0 le_rfl zero_le_one
  have hhalf : C / (r : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hrpos]
    linarith
  have hint := analyticParityCoefficient_saddle_integral 0 r (by norm_num) hrpos'
  have hamp : saddleParityAmplitude (saddleRadius r) 0 = 0 := rfl
  have hcoef : (analyticParityCoefficient 0 r : ℝ) = criticalCoefficient r := by
    simp [analyticParityCoefficient]
  rw [hamp, hcoef, pow_zero, one_mul] at hint
  rw [hint]
  unfold normalizedSaddleIntegral at hn
  set I := ∫ θ in (-Real.pi)..Real.pi, saddleRealKernel (saddleRadius r) 0 θ
  set S := Real.sqrt (2 * Real.pi * saddleVariance (saddleRadius r)) / (2 * Real.pi)
  have hS := saddle_normalizer_bound r hrpos'
  have hSpos : 0 < S := by
    have := saddleVariance_saddleRadius_pos r hrpos'
    positivity
  have hSI : 1 / 2 ≤ S * I := by
    have := (abs_le.mp (hn.trans hhalf)).1
    linarith
  have hI : 1 / (4 * Real.sqrt r) ≤ I := by
    have hsq := Real.sqrt_pos.mpr hrpos
    rw [div_le_iff₀ (by positivity)]
    have hI0 : 0 ≤ I := by
      by_contra hneg
      push Not at hneg
      have := mul_neg_of_pos_of_neg hSpos hneg
      linarith
    have := mul_le_mul_of_nonneg_left hS hI0
    nlinarith
  have hE := Real.exp_pos (criticalPolynomial (saddleRadius r))
  calc Real.exp (criticalPolynomial (saddleRadius r)) / (8 * Real.pi * Real.sqrt r)
      = Real.exp (criticalPolynomial (saddleRadius r)) / (2 * Real.pi) *
          (1 / (4 * Real.sqrt r)) := by field_simp; ring
    _ ≤ Real.exp (criticalPolynomial (saddleRadius r)) / (2 * Real.pi) * I :=
        mul_le_mul_of_nonneg_left hI (by positivity)

/-- The weighted profile sum, divided by `c_r`, is close to `exp(Δ(ρ))`. -/
theorem weightedProfileSum_saddle_error :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ r : ℕ, N ≤ r → ∀ (y₁ y₂ y₃ : ℂ) (δ : ℝ), 0 ≤ δ →
      ‖y₁ - 1‖ ≤ δ → ‖y₂ - 1‖ ≤ δ → ‖y₃ - 1‖ ≤ δ →
      ‖weightedProfileSum r y₁ y₂ y₃ / (criticalCoefficient r : ℂ) -
          Complex.exp (weightPerturbation y₁ y₂ y₃ (saddleRadius r))‖ ≤
        C * ‖Complex.exp (weightPerturbation y₁ y₂ y₃ (saddleRadius r))‖ *
          Real.exp (δ ^ 2 * saddleRadius r ^ 2) * δ * saddleRadius r ^ 2 / Real.sqrt r := by
  obtain ⟨N₁, hN₁, hlow⟩ := criticalCoefficient_saddle_lower
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (eventually_saddle_exp_le_inv_pow 2)
  refine ⟨416, by norm_num, max N₁ N₂, lt_of_lt_of_le hN₁ (le_max_left _ _), ?_⟩
  intro r hr y₁ y₂ y₃ δ hδ h₁ h₂ h₃
  have hr₁ : N₁ ≤ r := (le_max_left _ _).trans hr
  have hr₂ : N₂ ≤ r := (le_max_right _ _).trans hr
  have hrpos' : 0 < r := lt_of_lt_of_le hN₁ hr₁
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hrpos'
  have hsqr := Real.sqrt_pos.mpr hrpos
  have hlowr := hlow r hr₁
  have hout0 := hN₂ r hr₂
  set ρ := saddleRadius r with hρdef
  have hρ : 0 < ρ := saddleRadius_pos r hrpos'
  have hρ1 : 1 ≤ ρ := one_le_saddleRadius r hrpos'
  set Δ := weightPerturbation y₁ y₂ y₃ (ρ : ℂ) with hΔ
  set c := (criticalCoefficient r : ℝ) with hc
  set E := Real.exp (criticalPolynomial ρ) with hEdef
  have hEpos : 0 < E := Real.exp_pos _
  have hρr : 0 < ρ ^ r := pow_pos hρ r
  have hcρ : 0 < c * ρ ^ r := lt_of_lt_of_le (by positivity) hlowr
  have hcpos : 0 < c := (mul_pos_iff_of_pos_right hρr).mp hcρ
  -- The exact formula for the difference.
  set F : ℂ → ℂ := fun z ↦
    Complex.exp (weightPerturbation y₁ y₂ y₃ z + criticalComplexPolynomial z) -
      Complex.exp Δ * Complex.exp (weightPerturbation 1 1 1 z + criticalComplexPolynomial z)
    with hF
  have hFd : Differentiable ℂ F := by
    simp only [hF, weightPerturbation, criticalComplexPolynomial]
    fun_prop
  have hFs : ∀ z, HasSum (fun k ↦ (weightedProfileSum k y₁ y₂ y₃ -
      Complex.exp Δ * weightedProfileSum k 1 1 1) * z ^ k) (F z) := by
    intro z
    have h := (weightedProfileSum_hasSum y₁ y₂ y₃ z).sub
      ((weightedProfileSum_hasSum 1 1 1 z).mul_left (Complex.exp Δ))
    convert h using 1
    funext k
    ring
  have hcoef := coefficient_angular_of_hasSum hFd hFs r hρ
  rw [weightedProfileSum_one] at hcoef
  -- The pointwise bound on the integrand.
  have hpoint : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      ‖F (circleMap 0 ρ θ) * Complex.exp (-(r : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
        E * ‖Complex.exp Δ‖ * Real.exp (δ ^ 2 * (ρ / 2 + ρ ^ 2 / 6)) *
          (δ * (ρ / 2 + ρ ^ 2 / 3)) * saddleAngleMajorant r θ := by
    intro θ hθ
    have hθabs : |θ| ≤ Real.pi := abs_le.mpr hθ
    have hDA := norm_weightPerturbation_circle_sub_le_decay y₁ y₂ y₃ hδ hρ.le h₁ h₂ h₃ θ
    have hDθ := norm_weightPerturbation_circle_sub_le_angle y₁ y₂ y₃ hδ hρ.le h₁ h₂ h₃ θ
    have hmaj := abs_mul_exp_neg_decay_le r hrpos' hθabs
    set D := weightPerturbation y₁ y₂ y₃ (circleMap 0 ρ θ) - Δ with hD
    have hsplit : Complex.exp (weightPerturbation y₁ y₂ y₃ (circleMap 0 ρ θ) +
        criticalComplexPolynomial (circleMap 0 ρ θ)) =
        Complex.exp (criticalComplexPolynomial (circleMap 0 ρ θ)) * Complex.exp Δ *
          Complex.exp D := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [hD]
      ring
    have hFw : F (circleMap 0 ρ θ) = Complex.exp (criticalComplexPolynomial (circleMap 0 ρ θ)) *
        Complex.exp Δ * (Complex.exp D - 1) := by
      simp only [hF, weightPerturbation_one, zero_add]
      rw [hsplit]
      ring
    have hphase : ‖Complex.exp (-(r : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
      have : -(r : ℂ) * (θ : ℂ) * Complex.I = ((-(r : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hPw : ‖Complex.exp (criticalComplexPolynomial (circleMap 0 ρ θ))‖ =
        E * Real.exp (-saddleDecay ρ θ) := by
      rw [Complex.norm_exp, criticalComplexPolynomial_circle_re, sub_eq_add_neg, Real.exp_add]
    have hexpD := norm_exp_sub_one_le_mul_exp D
    have hexp : Real.exp (-saddleDecay ρ θ) *
        Real.exp (saddleDecay ρ θ / 2 + δ ^ 2 * (ρ / 2 + ρ ^ 2 / 6)) =
        Real.exp (-saddleDecay ρ θ / 2) * Real.exp (δ ^ 2 * (ρ / 2 + ρ ^ 2 / 6)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hkey : Real.exp (-saddleDecay ρ θ) * ‖Complex.exp D - 1‖ ≤
        Real.exp (δ ^ 2 * (ρ / 2 + ρ ^ 2 / 6)) * (δ * (ρ / 2 + ρ ^ 2 / 3)) *
          saddleAngleMajorant r θ := by
      calc Real.exp (-saddleDecay ρ θ) * ‖Complex.exp D - 1‖
          ≤ Real.exp (-saddleDecay ρ θ) * (‖D‖ * Real.exp ‖D‖) :=
            mul_le_mul_of_nonneg_left hexpD (Real.exp_pos _).le
        _ ≤ Real.exp (-saddleDecay ρ θ) * (δ * (ρ / 2 + ρ ^ 2 / 3) * |θ| *
              Real.exp (saddleDecay ρ θ / 2 + δ ^ 2 * (ρ / 2 + ρ ^ 2 / 6))) := by
            gcongr
        _ = Real.exp (δ ^ 2 * (ρ / 2 + ρ ^ 2 / 6)) * (δ * (ρ / 2 + ρ ^ 2 / 3)) *
              (|θ| * Real.exp (-saddleDecay ρ θ / 2)) := by
            rw [show Real.exp (-saddleDecay ρ θ) * (δ * (ρ / 2 + ρ ^ 2 / 3) * |θ| *
                Real.exp (saddleDecay ρ θ / 2 + δ ^ 2 * (ρ / 2 + ρ ^ 2 / 6))) =
                δ * (ρ / 2 + ρ ^ 2 / 3) * |θ| * (Real.exp (-saddleDecay ρ θ) *
                Real.exp (saddleDecay ρ θ / 2 + δ ^ 2 * (ρ / 2 + ρ ^ 2 / 6))) by ring, hexp]
            ring
        _ ≤ Real.exp (δ ^ 2 * (ρ / 2 + ρ ^ 2 / 6)) * (δ * (ρ / 2 + ρ ^ 2 / 3)) *
              saddleAngleMajorant r θ := by
            gcongr
    rw [norm_mul, hphase, mul_one, hFw, norm_mul, norm_mul, hPw]
    have hEΔ := norm_nonneg (Complex.exp Δ)
    calc E * Real.exp (-saddleDecay ρ θ) * ‖Complex.exp Δ‖ * ‖Complex.exp D - 1‖
        = E * ‖Complex.exp Δ‖ * (Real.exp (-saddleDecay ρ θ) * ‖Complex.exp D - 1‖) := by ring
      _ ≤ E * ‖Complex.exp Δ‖ * (Real.exp (δ ^ 2 * (ρ / 2 + ρ ^ 2 / 6)) *
            (δ * (ρ / 2 + ρ ^ 2 / 3)) * saddleAngleMajorant r θ) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = _ := by ring
  -- Integrate the pointwise bound.
  have hab : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hcont : Continuous (fun θ : ℝ ↦
      F (circleMap 0 ρ θ) * Complex.exp (-(r : ℂ) * (θ : ℂ) * Complex.I)) := by
    simp only [hF, weightPerturbation, criticalComplexPolynomial]
    fun_prop
  have hintegral : ‖∫ θ in (-Real.pi)..Real.pi,
      F (circleMap 0 ρ θ) * Complex.exp (-(r : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
        E * ‖Complex.exp Δ‖ * Real.exp (δ ^ 2 * (ρ / 2 + ρ ^ 2 / 6)) *
          (δ * (ρ / 2 + ρ ^ 2 / 3)) * (72 / r + 2 * Real.pi ^ 2 * Real.exp (-ρ / 32)) := by
    calc _ ≤ ∫ θ in (-Real.pi)..Real.pi,
          ‖F (circleMap 0 ρ θ) * Complex.exp (-(r : ℂ) * (θ : ℂ) * Complex.I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ θ in (-Real.pi)..Real.pi, E * ‖Complex.exp Δ‖ *
            Real.exp (δ ^ 2 * (ρ / 2 + ρ ^ 2 / 6)) * (δ * (ρ / 2 + ρ ^ 2 / 3)) *
              saddleAngleMajorant r θ := by
          apply intervalIntegral.integral_mono_on hab (hcont.norm.intervalIntegrable _ _)
            (((continuous_saddleAngleMajorant r).const_mul _).intervalIntegrable _ _) hpoint
      _ = E * ‖Complex.exp Δ‖ * Real.exp (δ ^ 2 * (ρ / 2 + ρ ^ 2 / 6)) *
            (δ * (ρ / 2 + ρ ^ 2 / 3)) * ∫ θ in (-Real.pi)..Real.pi, saddleAngleMajorant r θ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left (integral_saddleAngleMajorant_le r hrpos')
          positivity
  -- The outer arcs are small.
  have hout : Real.exp (-ρ / 32) ≤ 1 / r := by
    have hsq : Real.exp (-ρ / 32) ^ 2 = Real.exp (-ρ / 16) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h2 : Real.exp (-ρ / 32) ^ 2 ≤ (1 / (r : ℝ)) ^ 2 := by
      rw [hsq, div_pow, one_pow]
      exact hout0
    exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by positivity) (by norm_num)).mp h2
  have hsum : 72 / (r : ℝ) + 2 * Real.pi ^ 2 * Real.exp (-ρ / 32) ≤ 104 / r := by
    have hpi2 : 2 * Real.pi ^ 2 ≤ 32 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    have := mul_le_mul hpi2 hout (Real.exp_pos _).le (by norm_num)
    have h104 : (72 : ℝ) / r + 32 * (1 / r) = 104 / r := by ring
    linarith
  have hnorm2 : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hdiff : ‖weightedProfileSum r y₁ y₂ y₃ - Complex.exp Δ * (c : ℂ)‖ * ρ ^ r ≤
      (2 * Real.pi)⁻¹ * (E * ‖Complex.exp Δ‖ * Real.exp (δ ^ 2 * (ρ / 2 + ρ ^ 2 / 6)) *
        (δ * (ρ / 2 + ρ ^ 2 / 3)) * (104 / r)) := by
    have h := congrArg norm hcoef
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le, norm_mul,
      hnorm2] at h
    rw [show (c : ℂ) = (criticalCoefficient r : ℂ) by simp [hc], h]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply hintegral.trans
    apply mul_le_mul_of_nonneg_left hsum
    positivity
  have hκ : δ ^ 2 * (ρ / 2 + ρ ^ 2 / 6) ≤ δ ^ 2 * ρ ^ 2 := by
    have : ρ / 2 + ρ ^ 2 / 6 ≤ ρ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hL : δ * (ρ / 2 + ρ ^ 2 / 3) ≤ δ * ρ ^ 2 := by
    have : ρ / 2 + ρ ^ 2 / 3 ≤ ρ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this hδ
  have hE : E ≤ 8 * Real.pi * Real.sqrt r * (c * ρ ^ r) := by
    have h := hlowr
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hcpos.ne'
  have heq : weightedProfileSum r y₁ y₂ y₃ / (criticalCoefficient r : ℂ) - Complex.exp Δ =
      (weightedProfileSum r y₁ y₂ y₃ - Complex.exp Δ * (c : ℂ)) / (c : ℂ) := by
    rw [show (criticalCoefficient r : ℂ) = (c : ℂ) by simp [hc]]
    field_simp
  rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg hcpos.le, div_le_iff₀ hcpos]
  have h4 : (2 * Real.pi)⁻¹ * (8 * Real.pi) = 4 := by
    field_simp
    norm_num
  have hEΔ := norm_nonneg (Complex.exp Δ)
  have hmain : ‖weightedProfileSum r y₁ y₂ y₃ - Complex.exp Δ * (c : ℂ)‖ * ρ ^ r ≤
      (416 * ‖Complex.exp Δ‖ * Real.exp (δ ^ 2 * ρ ^ 2) * δ * ρ ^ 2 / Real.sqrt r * c) *
        ρ ^ r := by
    calc _ ≤ (2 * Real.pi)⁻¹ * (E * ‖Complex.exp Δ‖ * Real.exp (δ ^ 2 * (ρ / 2 + ρ ^ 2 / 6)) *
          (δ * (ρ / 2 + ρ ^ 2 / 3)) * (104 / r)) := hdiff
      _ ≤ (2 * Real.pi)⁻¹ * ((8 * Real.pi * Real.sqrt r * (c * ρ ^ r)) * ‖Complex.exp Δ‖ *
            Real.exp (δ ^ 2 * ρ ^ 2) * (δ * ρ ^ 2) * (104 / r)) := by
          gcongr
      _ = ((2 * Real.pi)⁻¹ * (8 * Real.pi)) * 104 *
            (‖Complex.exp Δ‖ * Real.exp (δ ^ 2 * ρ ^ 2) * δ * ρ ^ 2) *
              (Real.sqrt r / r) * c * ρ ^ r := by ring
      _ = _ := by
          rw [h4, Real.sqrt_div_self']
          ring
  exact le_of_mul_le_mul_right hmain hρr

end SymmetricSubgroupAsymptotics
