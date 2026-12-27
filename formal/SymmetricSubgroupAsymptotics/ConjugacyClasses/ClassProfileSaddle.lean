module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassCoefficientRatio

@[expose] public section

/-!
# Class profile sums with complex weights on the orbits

Give every orbit with action `C₂`, `V₄` or `D₈` a complex weight `y₁`, `y₂` or `y₃`. The class
profile sum `classWeightedProfileSum r y₁ y₂ y₃` is `2^r` times the coefficient of `z^r` in
`exp(y₁z/2 + y₂z²/24 + y₃z²/4 + z⁴/192)` (`classWeightedProfileSum_hasSum`). At `y = 1` the exponent
is `x/2 + 7x²/24 + x⁴/192`, the quartic of the class coefficients.

Let `Δ(z) = (y₁-1)z/2 + (y₂-1)z²/24 + (y₃-1)z²/4`, and let `ρ` be the saddle point of rank `r`.
If the weights are within `δ` of `1`, Cauchy's formula on the circle `|z| = ρ` gives
`|classWeightedProfileSum r y₁ y₂ y₃ / c̃_r - exp(Δ(ρ))| ≤ C |exp(Δ(ρ))| exp(δ²ρ²) δρ²/√r`
(`classWeightedProfileSum_saddle_error`).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace SymmetricSubgroupAsymptotics

open OrderMoments

/-- The class profile sum with the complex weights `y₁`, `y₂` and `y₃` on the orbits with actions
`C₂`, `V₄` and `D₈`. -/
def classWeightedProfileSum (r : ℕ) (y₁ y₂ y₃ : ℂ) : ℂ :=
  ∑ p ∈ criticalProfiles r, (p.classWeight : ℂ) * y₁ ^ p.c2 * y₂ ^ p.v4 * y₃ ^ p.d8

/-- The change of the exponent made by the weights. -/
def classWeightPerturbation (y₁ y₂ y₃ z : ℂ) : ℂ :=
  (y₁ - 1) * z / 2 + (y₂ - 1) * z ^ 2 / 24 + (y₃ - 1) * z ^ 2 / 4

theorem classWeightedProfileSum_one (r : ℕ) :
    classWeightedProfileSum r 1 1 1 = (classCoefficient r : ℂ) := by
  unfold classWeightedProfileSum classCoefficient
  rw [Complex.ofReal_sum]
  simp only [one_pow, mul_one, Complex.ofReal_ratCast]

@[simp] theorem classWeightPerturbation_one (z : ℂ) : classWeightPerturbation 1 1 1 z = 0 := by
  simp [classWeightPerturbation]

private def classProfileTerm (y₁ y₂ y₃ z : ℂ) (p : CriticalProfile) : ℂ :=
  (y₁ * z / 2) ^ p.c2 / (p.c2.factorial : ℂ) * ((y₂ * z ^ 2 / 24) ^ p.v4 / (p.v4.factorial : ℂ)) *
    ((y₃ * z ^ 2 / 4) ^ p.d8 / (p.d8.factorial : ℂ)) *
      ((z ^ 4 / 192) ^ p.e8 / (p.e8.factorial : ℂ))

private def classProfileEquiv : CriticalProfile ≃ ((ℕ × ℕ) × ℕ) × ℕ where
  toFun p := (((p.c2, p.v4), p.d8), p.e8)
  invFun t := ⟨t.1.1.1, t.1.1.2, t.1.2, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem class_hasSum_mul_norm {α β : Type*} {f : α → ℂ} {g : β → ℂ} {s t : ℂ}
    (hf : HasSum f s) (hg : HasSum g t) (hfn : Summable (fun a ↦ ‖f a‖))
    (hgn : Summable (fun b ↦ ‖g b‖)) :
    HasSum (fun x : α × β ↦ f x.1 * g x.2) (s * t) ∧
      Summable (fun x : α × β ↦ ‖f x.1 * g x.2‖) :=
  ⟨hf.mul hg (summable_mul_of_summable_norm hfn hgn), hfn.mul_norm hgn⟩

private theorem class_exp_hasSum (w : ℂ) :
    HasSum (fun n : ℕ ↦ w ^ n / (n.factorial : ℂ)) (Complex.exp w) ∧
      Summable (fun n : ℕ ↦ ‖w ^ n / (n.factorial : ℂ)‖) :=
  ⟨by simpa only [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp w,
    NormedSpace.norm_expSeries_div_summable w⟩

private theorem classProfileTerm_hasSum (y₁ y₂ y₃ z : ℂ) :
    HasSum (classProfileTerm y₁ y₂ y₃ z)
      (Complex.exp (classWeightPerturbation y₁ y₂ y₃ z +
        quarticComplexPolynomial (weightedQuadratic 1) (weightedQuartic 1) z)) := by
  obtain ⟨hA, hAn⟩ := class_exp_hasSum (y₁ * z / 2)
  obtain ⟨hB, hBn⟩ := class_exp_hasSum (y₂ * z ^ 2 / 24)
  obtain ⟨hC, hCn⟩ := class_exp_hasSum (y₃ * z ^ 2 / 4)
  obtain ⟨hD, hDn⟩ := class_exp_hasSum (z ^ 4 / 192)
  obtain ⟨hAB, hABn⟩ := class_hasSum_mul_norm hA hB hAn hBn
  obtain ⟨hABC, hABCn⟩ := class_hasSum_mul_norm hAB hC hABn hCn
  obtain ⟨hABCD, -⟩ := class_hasSum_mul_norm hABC hD hABCn hDn
  have h := (classProfileEquiv.hasSum_iff).mpr hABCD
  have hexp : Complex.exp (y₁ * z / 2) * Complex.exp (y₂ * z ^ 2 / 24) *
      Complex.exp (y₃ * z ^ 2 / 4) * Complex.exp (z ^ 4 / 192) =
      Complex.exp (classWeightPerturbation y₁ y₂ y₃ z +
        quarticComplexPolynomial (weightedQuadratic 1) (weightedQuartic 1) z) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    unfold classWeightPerturbation quarticComplexPolynomial weightedQuadratic weightedQuartic
    push_cast
    ring
  rw [← hexp]
  convert h using 1
  funext p
  rfl

private theorem classProfileTerm_eq (y₁ y₂ y₃ z : ℂ) (p : CriticalProfile) :
    classProfileTerm y₁ y₂ y₃ z p =
      (p.classWeight : ℂ) * y₁ ^ p.c2 * y₂ ^ p.v4 * y₃ ^ p.d8 / 2 ^ p.rank * z ^ p.rank := by
  unfold classProfileTerm CriticalProfile.classWeight CriticalProfile.rank
  have h24 : (24 : ℂ) = 2 ^ 2 * 6 := by norm_num
  have h4 : (4 : ℂ) = 2 ^ 2 := by norm_num
  have h192 : (192 : ℂ) = 2 ^ 4 * 12 := by norm_num
  rw [h24, h4, h192]
  push_cast
  simp only [div_pow, mul_pow, one_div, inv_pow, mul_inv, pow_add, pow_mul, div_eq_mul_inv]
  ring

private theorem classProfileTerm_fibre (y₁ y₂ y₃ z : ℂ) (r : ℕ) :
    (∑' p : (fun p : CriticalProfile ↦ p.rank) ⁻¹' {r}, classProfileTerm y₁ y₂ y₃ z p) =
      classWeightedProfileSum r y₁ y₂ y₃ / 2 ^ r * z ^ r := by
  classical
  rw [tsum_subtype]
  have hfinite : (∑' p, ((fun p : CriticalProfile ↦ p.rank) ⁻¹' {r}).indicator
      (classProfileTerm y₁ y₂ y₃ z) p) =
      ∑ p ∈ criticalProfiles r, ((fun p : CriticalProfile ↦ p.rank) ⁻¹' {r}).indicator
        (classProfileTerm y₁ y₂ y₃ z) p := by
    apply tsum_eq_sum
    intro p hp
    apply Set.indicator_of_notMem
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact fun h ↦ hp ((mem_criticalProfiles r p).mpr h)
  rw [hfinite, classWeightedProfileSum, Finset.sum_div, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hr : p.rank = r := (mem_criticalProfiles r p).mp hp
  rw [Set.indicator_of_mem (by simpa using hr), classProfileTerm_eq, hr]

/-- The class profile sums, divided by `2^r`, are the coefficients of an exponential. -/
theorem classWeightedProfileSum_hasSum (y₁ y₂ y₃ z : ℂ) :
    HasSum (fun r : ℕ ↦ classWeightedProfileSum r y₁ y₂ y₃ / 2 ^ r * z ^ r)
      (Complex.exp (classWeightPerturbation y₁ y₂ y₃ z +
        quarticComplexPolynomial (weightedQuadratic 1) (weightedQuartic 1) z)) := by
  have h := (classProfileTerm_hasSum y₁ y₂ y₃ z).tsum_fiberwise
    (fun p : CriticalProfile ↦ p.rank)
  simpa only [classProfileTerm_fibre] using h

/-! ### The perturbation on the circle -/

theorem weightedQuadratic_one : weightedQuadratic 1 = 7 / 24 := by
  unfold weightedQuadratic; norm_num

theorem classWeightPerturbation_circle_sub (y₁ y₂ y₃ : ℂ) (ρ θ : ℝ) :
    classWeightPerturbation y₁ y₂ y₃ (circleMap 0 ρ θ) - classWeightPerturbation y₁ y₂ y₃ ρ =
      (y₁ - 1) * (ρ / 2 : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) - 1) +
        ((y₂ - 1) / 24 + (y₃ - 1) / 4) * (ρ : ℂ) ^ 2 *
          (Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1) := by
  have h2 : Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [h2]
  simp only [classWeightPerturbation, circleMap, zero_add]
  ring

theorem norm_classWeightPerturbation_circle_sub_le (y₁ y₂ y₃ : ℂ) {δ ρ : ℝ} (hδ : 0 ≤ δ)
    (hρ : 0 ≤ ρ) (h₁ : ‖y₁ - 1‖ ≤ δ) (h₂ : ‖y₂ - 1‖ ≤ δ) (h₃ : ‖y₃ - 1‖ ≤ δ) (θ : ℝ) :
    ‖classWeightPerturbation y₁ y₂ y₃ (circleMap 0 ρ θ) - classWeightPerturbation y₁ y₂ y₃ ρ‖ ≤
      δ * (ρ / 2) * ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ +
        δ * (7 * ρ ^ 2 / 24) * ‖Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1‖ := by
  rw [classWeightPerturbation_circle_sub]
  have hc : ‖(y₂ - 1) / 24 + (y₃ - 1) / 4‖ ≤ 7 * δ / 24 := by
    have e : ‖(y₂ - 1) / 24 + (y₃ - 1) / 4‖ ≤ ‖y₂ - 1‖ / 24 + ‖y₃ - 1‖ / 4 := by
      calc ‖(y₂ - 1) / 24 + (y₃ - 1) / 4‖ ≤ ‖(y₂ - 1) / 24‖ + ‖(y₃ - 1) / 4‖ := norm_add_le _ _
        _ = ‖y₂ - 1‖ / 24 + ‖y₃ - 1‖ / 4 := by
          rw [norm_div, norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
    linarith
  have hρ2 : ‖(ρ / 2 : ℂ)‖ = ρ / 2 := by
    rw [norm_div, Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg hρ]
  have hρsq : ‖(ρ : ℂ) ^ 2‖ = ρ ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ]
  set X := ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖
  set Y := ‖Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1‖
  have hX : 0 ≤ X := norm_nonneg _
  have hY : 0 ≤ Y := norm_nonneg _
  have e1 : ‖(y₁ - 1) * (ρ / 2 : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) - 1)‖ =
      ‖y₁ - 1‖ * (ρ / 2) * X := by rw [norm_mul, norm_mul, hρ2]
  have e2 : ‖((y₂ - 1) / 24 + (y₃ - 1) / 4) * (ρ : ℂ) ^ 2 *
      (Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1)‖ =
      ‖(y₂ - 1) / 24 + (y₃ - 1) / 4‖ * ρ ^ 2 * Y := by rw [norm_mul, norm_mul, hρsq]
  have b1 : ‖y₁ - 1‖ * (ρ / 2) * X ≤ δ * (ρ / 2) * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by positivity)) hX
  have b2 : ‖(y₂ - 1) / 24 + (y₃ - 1) / 4‖ * ρ ^ 2 * Y ≤ 7 * δ / 24 * ρ ^ 2 * Y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hY
  have := norm_add_le ((y₁ - 1) * (ρ / 2 : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) - 1))
    (((y₂ - 1) / 24 + (y₃ - 1) / 4) * (ρ : ℂ) ^ 2 *
      (Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1))
  rw [e1, e2] at this
  have e3 : 7 * δ / 24 * ρ ^ 2 * Y = δ * (7 * ρ ^ 2 / 24) * Y := by ring
  linarith

/-- The change of the perturbation is at most half the decay, plus a constant. -/
theorem norm_classWeightPerturbation_circle_sub_le_decay (y₁ y₂ y₃ : ℂ) {δ ρ : ℝ} (hδ : 0 ≤ δ)
    (hρ : 0 ≤ ρ) (h₁ : ‖y₁ - 1‖ ≤ δ) (h₂ : ‖y₂ - 1‖ ≤ δ) (h₃ : ‖y₃ - 1‖ ≤ δ) (θ : ℝ) :
    ‖classWeightPerturbation y₁ y₂ y₃ (circleMap 0 ρ θ) - classWeightPerturbation y₁ y₂ y₃ ρ‖ ≤
      quarticDecay (weightedQuadratic 1) (weightedQuartic 1) ρ θ / 2 +
        δ ^ 2 * (ρ / 2 + 7 * ρ ^ 2 / 24) := by
  have h := norm_classWeightPerturbation_circle_sub_le y₁ y₂ y₃ hδ hρ h₁ h₂ h₃ θ
  have hX := norm_exp_I_sub_one_sq θ
  have hY := norm_exp_I_sub_one_sq (2 * θ)
  set X := ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖
  set Y := ‖Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1‖
  have h4 : 0 ≤ (weightedQuartic 1 * ρ ^ 4) * (1 - Real.cos (4 * θ)) :=
    mul_nonneg (mul_nonneg (weightedQuartic_pos 1).le (by positivity))
      (sub_nonneg.mpr (Real.cos_le_one _))
  have hA : ρ / 4 * X ^ 2 + 7 * ρ ^ 2 / 48 * Y ^ 2 ≤
      quarticDecay (weightedQuadratic 1) (weightedQuartic 1) ρ θ := by
    unfold quarticDecay
    rw [weightedQuadratic_one, hX, hY]
    linarith
  have hsq1 : 0 ≤ ρ / 8 * (X - 2 * δ) ^ 2 := by positivity
  have hsq2 : 0 ≤ 7 * ρ ^ 2 / 96 * (Y - 2 * δ) ^ 2 := by positivity
  nlinarith

/-- The change of the perturbation is linear in the angle. -/
theorem norm_classWeightPerturbation_circle_sub_le_angle (y₁ y₂ y₃ : ℂ) {δ ρ : ℝ} (hδ : 0 ≤ δ)
    (hρ : 0 ≤ ρ) (h₁ : ‖y₁ - 1‖ ≤ δ) (h₂ : ‖y₂ - 1‖ ≤ δ) (h₃ : ‖y₃ - 1‖ ≤ δ) (θ : ℝ) :
    ‖classWeightPerturbation y₁ y₂ y₃ (circleMap 0 ρ θ) - classWeightPerturbation y₁ y₂ y₃ ρ‖ ≤
      δ * (ρ / 2 + 7 * ρ ^ 2 / 12) * |θ| := by
  have h := norm_classWeightPerturbation_circle_sub_le y₁ y₂ y₃ hδ hρ h₁ h₂ h₃ θ
  have hX := norm_exp_I_sub_one_le θ
  have hY := norm_exp_I_sub_one_le (2 * θ)
  rw [abs_mul, abs_two] at hY
  have h1 := mul_le_mul_of_nonneg_left hX (show 0 ≤ δ * (ρ / 2) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hY (show 0 ≤ δ * (7 * ρ ^ 2 / 24) by positivity)
  have e : δ * (ρ / 2 + 7 * ρ ^ 2 / 12) * |θ| =
      δ * (ρ / 2) * |θ| + δ * (7 * ρ ^ 2 / 24) * (2 * |θ|) := by ring
  rw [e]
  linarith

/-! ### The angular majorant -/

/-- The Gaussian and outer majorant of `|θ| exp(-A(θ)/2)` on `[-π, π]`. -/
def classAngleMajorant (r : ℕ) (θ : ℝ) : ℝ :=
  6 / Real.sqrt r * Real.exp (-(r : ℝ) * θ ^ 2 / 32) +
    Real.pi * Real.exp (-weightedRadius 1 r / 32)

theorem abs_mul_exp_neg_classDecay_le (r : ℕ) (hr : 0 < r) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    |θ| * Real.exp (-quarticDecay (weightedQuadratic 1) (weightedQuartic 1)
      (weightedRadius 1 r) θ / 2) ≤ classAngleMajorant r θ := by
  have hb := (weightedQuadratic_pos 1).le
  have hc := (weightedQuartic_pos 1).le
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hρ : 0 < weightedRadius 1 r := quarticRadius_pos hb hc r hr
  have hsq := Real.sqrt_pos.mpr hrpos
  have h1 : 0 ≤ 6 / Real.sqrt r * Real.exp (-(r : ℝ) * θ ^ 2 / 32) := by positivity
  have h2 : 0 ≤ Real.pi * Real.exp (-weightedRadius 1 r / 32) := by positivity
  unfold classAngleMajorant
  by_cases hcθ : |θ| ≤ Real.pi / 4
  · have hA : (r : ℝ) * θ ^ 2 / 8 ≤
        quarticDecay (weightedQuadratic 1) (weightedQuartic 1) (weightedRadius 1 r) θ :=
      quarticDecay_central_lower hb hc r hr hcθ
    have hexp : Real.exp (-quarticDecay (weightedQuadratic 1) (weightedQuartic 1)
        (weightedRadius 1 r) θ / 2) ≤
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
    calc |θ| * Real.exp (-quarticDecay (weightedQuadratic 1) (weightedQuartic 1)
          (weightedRadius 1 r) θ / 2)
        ≤ |θ| * (Real.exp (-(r : ℝ) * θ ^ 2 / 32) * Real.exp (-(r : ℝ) * θ ^ 2 / 32)) :=
          mul_le_mul_of_nonneg_left hexp (abs_nonneg θ)
      _ = (|θ| * Real.exp (-(r : ℝ) * θ ^ 2 / 32)) * Real.exp (-(r : ℝ) * θ ^ 2 / 32) := by ring
      _ ≤ 6 / Real.sqrt r * Real.exp (-(r : ℝ) * θ ^ 2 / 32) :=
          mul_le_mul_of_nonneg_right hθe (Real.exp_pos _).le
      _ ≤ _ := le_add_of_nonneg_right h2
  · have hc' : Real.pi / 4 < |θ| := not_le.mp hcθ
    have hA : weightedRadius 1 r / 16 ≤
        quarticDecay (weightedQuadratic 1) (weightedQuartic 1) (weightedRadius 1 r) θ :=
      quarticDecay_outer_lower hb hc hρ.le hc'.le hθ
    have hexp : Real.exp (-quarticDecay (weightedQuadratic 1) (weightedQuartic 1)
        (weightedRadius 1 r) θ / 2) ≤ Real.exp (-weightedRadius 1 r / 32) :=
      Real.exp_le_exp.mpr (by linarith)
    calc |θ| * Real.exp (-quarticDecay (weightedQuadratic 1) (weightedQuartic 1)
          (weightedRadius 1 r) θ / 2)
        ≤ Real.pi * Real.exp (-weightedRadius 1 r / 32) :=
          mul_le_mul hθ hexp (Real.exp_pos _).le Real.pi_pos.le
      _ ≤ _ := le_add_of_nonneg_left h1

theorem continuous_classAngleMajorant (r : ℕ) : Continuous (classAngleMajorant r) := by
  unfold classAngleMajorant
  fun_prop

theorem integral_classAngleMajorant_le (r : ℕ) (hr : 0 < r) :
    (∫ θ in (-Real.pi)..Real.pi, classAngleMajorant r θ) ≤
      72 / r + 2 * Real.pi ^ 2 * Real.exp (-weightedRadius 1 r / 32) := by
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
  have hint : (∫ θ in (-Real.pi)..Real.pi, Real.exp (-(r : ℝ) * θ ^ 2 / 32)) ≤
      12 / Real.sqrt r := by
    rw [intervalIntegral.integral_of_le hab]
    calc _ ≤ ∫ θ : ℝ, Real.exp (-(r : ℝ) * θ ^ 2 / 32) :=
          setIntegral_le_integral hgi (Filter.Eventually.of_forall fun θ ↦ (Real.exp_pos _).le)
      _ ≤ _ := by rw [hfull]; exact hsqrt
  unfold classAngleMajorant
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
  nlinarith [Real.exp_pos (-weightedRadius 1 r / 32)]

/-! ### The estimate -/

/-- The coefficient `C_r(1)` is at least `e^{P(ρ)} ρ^{-r} / (8π√r)`, for large `r`. -/
theorem classCriticalCoefficient_saddle_lower :
    ∃ N : ℕ, 0 < N ∧ ∀ r : ℕ, N ≤ r →
      Real.exp (quarticPolynomial (weightedQuadratic 1) (weightedQuartic 1)
          (weightedRadius 1 r)) / (8 * Real.pi * Real.sqrt r) ≤
        (weightedCriticalCoefficient 1 r : ℝ) * weightedRadius 1 r ^ r := by
  have hb := (weightedQuadratic_pos 1).le
  have hc := (weightedQuartic_pos 1).le
  obtain ⟨C, hC, N, hN, h⟩ := normalizedQuarticIntegral_rank_error hb hc
  refine ⟨max N (Nat.ceil (2 * C)), lt_of_lt_of_le (by omega) (le_max_left _ _), ?_⟩
  intro r hr
  have hrN : N ≤ r := (le_max_left _ _).trans hr
  have hrC : (Nat.ceil (2 * C) : ℝ) ≤ r := by exact_mod_cast (le_max_right _ _).trans hr
  have hrpos' : 0 < r := lt_of_lt_of_le (by omega) hrN
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hrpos'
  have h2C : 2 * C ≤ r := (Nat.le_ceil _).trans hrC
  have hn : |normalizedQuarticIntegral (weightedQuadratic 1) (weightedQuartic 1)
      (weightedRadius 1 r) 0 - 1| ≤ C / (r : ℝ) := h r hrN 0 le_rfl zero_le_one
  have hhalf : C / (r : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hrpos]
    linarith
  have hint := weightedParityCoefficient_saddle_integral 1 0 r (by norm_num) hrpos'
  have hamp : weightedAmplitude 1 0 (weightedRadius 1 r) = 0 := by simp [weightedAmplitude]
  have hcoef : (weightedParityCoefficient 1 0 r : ℝ) = weightedCriticalCoefficient 1 r := by
    simp [weightedParityCoefficient]
  rw [hamp, hcoef, pow_zero, one_mul] at hint
  rw [hint]
  unfold normalizedQuarticIntegral at hn
  set I := ∫ θ in (-Real.pi)..Real.pi, quarticRealKernel (weightedQuadratic 1) (weightedQuartic 1)
    (weightedRadius 1 r) 0 θ
  set S := Real.sqrt (2 * Real.pi * quarticVariance (weightedQuadratic 1) (weightedQuartic 1)
    (weightedRadius 1 r)) / (2 * Real.pi)
  have hS : S ≤ 2 * Real.sqrt (r : ℝ) := quartic_normalizer_bound hb hc r hrpos'
  have hSpos : 0 < S := by
    have : 0 < quarticVariance (weightedQuadratic 1) (weightedQuartic 1) (weightedRadius 1 r) :=
      quarticVariance_pos hb hc (quarticRadius_pos hb hc r hrpos')
    positivity
  have hSI : 1 / 2 ≤ S * I := by
    have := (abs_le.mp (hn.trans hhalf)).1
    linarith
  have hI : 1 / (4 * Real.sqrt r) ≤ I := by
    have hsq := Real.sqrt_pos.mpr hrpos
    rw [div_le_iff₀ (by positivity)]
    have hI0 : 0 ≤ I := by
      by_contra hneg
      have hneg' : I < 0 := not_le.mp hneg
      have := mul_neg_of_pos_of_neg hSpos hneg'
      linarith
    have := mul_le_mul_of_nonneg_left hS hI0
    nlinarith
  have hE := Real.exp_pos (quarticPolynomial (weightedQuadratic 1) (weightedQuartic 1)
    (weightedRadius 1 r))
  calc Real.exp (quarticPolynomial (weightedQuadratic 1) (weightedQuartic 1)
        (weightedRadius 1 r)) / (8 * Real.pi * Real.sqrt r)
      = Real.exp (quarticPolynomial (weightedQuadratic 1) (weightedQuartic 1)
          (weightedRadius 1 r)) / (2 * Real.pi) * (1 / (4 * Real.sqrt r)) := by
        field_simp; ring
    _ ≤ Real.exp (quarticPolynomial (weightedQuadratic 1) (weightedQuartic 1)
          (weightedRadius 1 r)) / (2 * Real.pi) * I :=
        mul_le_mul_of_nonneg_left hI (by positivity)

set_option maxHeartbeats 400000 in
/-- The class profile sum with weights, divided by `c̃_r`, is close to `exp(Δ(ρ))`. -/
theorem classWeightedProfileSum_saddle_error :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ r : ℕ, N ≤ r → ∀ (y₁ y₂ y₃ : ℂ) (δ : ℝ), 0 ≤ δ →
      ‖y₁ - 1‖ ≤ δ → ‖y₂ - 1‖ ≤ δ → ‖y₃ - 1‖ ≤ δ →
      ‖classWeightedProfileSum r y₁ y₂ y₃ / (classCoefficient r : ℂ) -
          Complex.exp (classWeightPerturbation y₁ y₂ y₃ (weightedRadius 1 r))‖ ≤
        C * ‖Complex.exp (classWeightPerturbation y₁ y₂ y₃ (weightedRadius 1 r))‖ *
          Real.exp (δ ^ 2 * weightedRadius 1 r ^ 2) * δ * weightedRadius 1 r ^ 2 /
            Real.sqrt r := by
  have hb0 := (weightedQuadratic_pos 1).le
  have hc0 := (weightedQuartic_pos 1).le
  obtain ⟨N₁, hN₁, hlow⟩ := classCriticalCoefficient_saddle_lower
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 / 2 + 2 * weightedQuadratic 1 + 4 * weightedQuartic 1 :=
    ⟨_, rfl⟩
  have hKh : 1 / 2 ≤ K := by rw [hK]; linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 40320 * 16 ^ 8 * K ^ 2 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith
  refine ⟨8 * (72 + 32 * A), by positivity, max N₁ (⌈K⌉₊ + 1),
    lt_of_lt_of_le hN₁ (le_max_left _ _), ?_⟩
  intro r hr y₁ y₂ y₃ δ hδ h₁ h₂ h₃
  have hr₁ : N₁ ≤ r := (le_max_left _ _).trans hr
  have hr₂ := (le_max_right N₁ (⌈K⌉₊ + 1)).trans hr
  have hrK : K ≤ (r : ℝ) :=
    (Nat.le_ceil K).trans (by exact_mod_cast (show ⌈K⌉₊ ≤ r by omega))
  have hrpos' : 0 < r := lt_of_lt_of_le hN₁ hr₁
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hrpos'
  have hsqr := Real.sqrt_pos.mpr hrpos
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (weightedCriticalCoefficient 1 r : ℝ) := ⟨_, rfl⟩
  have hlowr := hlow r hr₁
  rw [← hc] at hlowr
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = weightedRadius 1 r := ⟨_, rfl⟩
  rw [← hρdef] at hlowr ⊢
  have hρ : 0 < ρ := by rw [hρdef]; exact quarticRadius_pos hb0 hc0 r hrpos'
  have hρ1 : 1 ≤ ρ := by
    rw [hρdef]
    exact (quarticRadius_pow_four_lower hb0 hc0 r (by rw [← hK]; exact hrK)).1
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℂ, Δ = classWeightPerturbation y₁ y₂ y₃ (ρ : ℂ) := ⟨_, rfl⟩
  rw [← hΔ]
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E =
      Real.exp (quarticPolynomial (weightedQuadratic 1) (weightedQuartic 1) ρ) := ⟨_, rfl⟩
  rw [← hEdef] at hlowr
  have hEpos : 0 < E := by rw [hEdef]; exact Real.exp_pos _
  have hρr : 0 < ρ ^ r := pow_pos hρ r
  have hcρ : 0 < c * ρ ^ r := lt_of_lt_of_le (by positivity) hlowr
  have hcpos : 0 < c := (mul_pos_iff_of_pos_right hρr).mp hcρ
  have hcc : (classCoefficient r : ℂ) = 2 ^ r * (c : ℂ) := by
    rw [classCoefficient_eq_weighted, hc]
    push_cast
    ring
  -- The exact formula for the difference.
  set F : ℂ → ℂ := fun z ↦
    Complex.exp (classWeightPerturbation y₁ y₂ y₃ z +
        quarticComplexPolynomial (weightedQuadratic 1) (weightedQuartic 1) z) -
      Complex.exp Δ * Complex.exp (classWeightPerturbation 1 1 1 z +
        quarticComplexPolynomial (weightedQuadratic 1) (weightedQuartic 1) z)
    with hF
  have hFd : Differentiable ℂ F := by
    simp only [hF, classWeightPerturbation, quarticComplexPolynomial]
    fun_prop
  have hFs : ∀ z, HasSum (fun k ↦ (classWeightedProfileSum k y₁ y₂ y₃ / 2 ^ k -
      Complex.exp Δ * (classWeightedProfileSum k 1 1 1 / 2 ^ k)) * z ^ k) (F z) := by
    intro z
    have h := (classWeightedProfileSum_hasSum y₁ y₂ y₃ z).sub
      ((classWeightedProfileSum_hasSum 1 1 1 z).mul_left (Complex.exp Δ))
    convert h using 1
    funext k
    ring
  have hcoef := coefficient_angular_of_hasSum hFd hFs r hρ
  rw [classWeightedProfileSum_one, hcc,
    mul_div_cancel_left₀ _ (pow_ne_zero r (two_ne_zero : (2 : ℂ) ≠ 0))] at hcoef
  -- The pointwise bound on the integrand.
  have hpoint : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      ‖F (circleMap 0 ρ θ) * Complex.exp (-(r : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
        E * ‖Complex.exp Δ‖ * Real.exp (δ ^ 2 * (ρ / 2 + 7 * ρ ^ 2 / 24)) *
          (δ * (ρ / 2 + 7 * ρ ^ 2 / 12)) * classAngleMajorant r θ := by
    intro θ hθ
    have hθabs : |θ| ≤ Real.pi := abs_le.mpr hθ
    have hDA := norm_classWeightPerturbation_circle_sub_le_decay y₁ y₂ y₃ hδ hρ.le h₁ h₂ h₃ θ
    have hDθ := norm_classWeightPerturbation_circle_sub_le_angle y₁ y₂ y₃ hδ hρ.le h₁ h₂ h₃ θ
    have hmaj := abs_mul_exp_neg_classDecay_le r hrpos' hθabs
    rw [← hρdef] at hmaj
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = quarticDecay (weightedQuadratic 1) (weightedQuartic 1) ρ θ :=
      ⟨_, rfl⟩
    rw [← hQ] at hDA hmaj
    set D := classWeightPerturbation y₁ y₂ y₃ (circleMap 0 ρ θ) - Δ with hD
    rw [← hΔ] at hDA hDθ
    have hsplit : Complex.exp (classWeightPerturbation y₁ y₂ y₃ (circleMap 0 ρ θ) +
        quarticComplexPolynomial (weightedQuadratic 1) (weightedQuartic 1) (circleMap 0 ρ θ)) =
        Complex.exp (quarticComplexPolynomial (weightedQuadratic 1) (weightedQuartic 1)
          (circleMap 0 ρ θ)) * Complex.exp Δ * Complex.exp D := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [hD]
      ring
    have hFw : F (circleMap 0 ρ θ) = Complex.exp (quarticComplexPolynomial (weightedQuadratic 1)
        (weightedQuartic 1) (circleMap 0 ρ θ)) * Complex.exp Δ * (Complex.exp D - 1) := by
      simp only [hF, classWeightPerturbation_one, zero_add]
      rw [hsplit]
      ring
    have hphase : ‖Complex.exp (-(r : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
      have : -(r : ℂ) * (θ : ℂ) * Complex.I = ((-(r : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hPw : ‖Complex.exp (quarticComplexPolynomial (weightedQuadratic 1) (weightedQuartic 1)
        (circleMap 0 ρ θ))‖ = E * Real.exp (-Q) := by
      rw [Complex.norm_exp, quarticComplexPolynomial_circle_re, sub_eq_add_neg, Real.exp_add,
        hEdef, hQ]
    have hexpD := norm_exp_sub_one_le_mul_exp D
    have hexp : Real.exp (-Q) * Real.exp (Q / 2 + δ ^ 2 * (ρ / 2 + 7 * ρ ^ 2 / 24)) =
        Real.exp (-Q / 2) * Real.exp (δ ^ 2 * (ρ / 2 + 7 * ρ ^ 2 / 24)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hL0 : 0 ≤ δ * (ρ / 2 + 7 * ρ ^ 2 / 12) := by positivity
    have hkey : Real.exp (-Q) * ‖Complex.exp D - 1‖ ≤
        Real.exp (δ ^ 2 * (ρ / 2 + 7 * ρ ^ 2 / 24)) * (δ * (ρ / 2 + 7 * ρ ^ 2 / 12)) *
          classAngleMajorant r θ := by
      have s1 : ‖D‖ * Real.exp ‖D‖ ≤ δ * (ρ / 2 + 7 * ρ ^ 2 / 12) * |θ| *
          Real.exp (Q / 2 + δ ^ 2 * (ρ / 2 + 7 * ρ ^ 2 / 24)) :=
        mul_le_mul hDθ (Real.exp_le_exp.mpr hDA) (Real.exp_pos _).le (by positivity)
      calc Real.exp (-Q) * ‖Complex.exp D - 1‖
          ≤ Real.exp (-Q) * (‖D‖ * Real.exp ‖D‖) :=
            mul_le_mul_of_nonneg_left hexpD (Real.exp_pos _).le
        _ ≤ Real.exp (-Q) * (δ * (ρ / 2 + 7 * ρ ^ 2 / 12) * |θ| *
              Real.exp (Q / 2 + δ ^ 2 * (ρ / 2 + 7 * ρ ^ 2 / 24))) :=
            mul_le_mul_of_nonneg_left s1 (Real.exp_pos _).le
        _ = Real.exp (δ ^ 2 * (ρ / 2 + 7 * ρ ^ 2 / 24)) * (δ * (ρ / 2 + 7 * ρ ^ 2 / 12)) *
              (|θ| * Real.exp (-Q / 2)) := by
            rw [show Real.exp (-Q) * (δ * (ρ / 2 + 7 * ρ ^ 2 / 12) * |θ| *
                Real.exp (Q / 2 + δ ^ 2 * (ρ / 2 + 7 * ρ ^ 2 / 24))) =
                δ * (ρ / 2 + 7 * ρ ^ 2 / 12) * |θ| * (Real.exp (-Q) *
                Real.exp (Q / 2 + δ ^ 2 * (ρ / 2 + 7 * ρ ^ 2 / 24))) by ring, hexp]
            ring
        _ ≤ Real.exp (δ ^ 2 * (ρ / 2 + 7 * ρ ^ 2 / 24)) * (δ * (ρ / 2 + 7 * ρ ^ 2 / 12)) *
              classAngleMajorant r θ :=
            mul_le_mul_of_nonneg_left hmaj (mul_nonneg (Real.exp_pos _).le hL0)
    rw [norm_mul, hphase, mul_one, hFw, norm_mul, norm_mul, hPw]
    have hEΔ := norm_nonneg (Complex.exp Δ)
    calc E * Real.exp (-Q) * ‖Complex.exp Δ‖ * ‖Complex.exp D - 1‖
        = E * ‖Complex.exp Δ‖ * (Real.exp (-Q) * ‖Complex.exp D - 1‖) := by ring
      _ ≤ E * ‖Complex.exp Δ‖ * (Real.exp (δ ^ 2 * (ρ / 2 + 7 * ρ ^ 2 / 24)) *
            (δ * (ρ / 2 + 7 * ρ ^ 2 / 12)) * classAngleMajorant r θ) :=
          mul_le_mul_of_nonneg_left hkey (mul_nonneg hEpos.le hEΔ)
      _ = _ := by ring
  -- Integrate the pointwise bound.
  have hab : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hcont : Continuous (fun θ : ℝ ↦
      F (circleMap 0 ρ θ) * Complex.exp (-(r : ℂ) * (θ : ℂ) * Complex.I)) := by
    simp only [hF, classWeightPerturbation, quarticComplexPolynomial]
    fun_prop
  have hM0 : 0 ≤ E * ‖Complex.exp Δ‖ * Real.exp (δ ^ 2 * (ρ / 2 + 7 * ρ ^ 2 / 24)) *
      (δ * (ρ / 2 + 7 * ρ ^ 2 / 12)) := by positivity
  have hintegral : ‖∫ θ in (-Real.pi)..Real.pi,
      F (circleMap 0 ρ θ) * Complex.exp (-(r : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
        E * ‖Complex.exp Δ‖ * Real.exp (δ ^ 2 * (ρ / 2 + 7 * ρ ^ 2 / 24)) *
          (δ * (ρ / 2 + 7 * ρ ^ 2 / 12)) *
            (72 / r + 2 * Real.pi ^ 2 * Real.exp (-ρ / 32)) := by
    calc _ ≤ ∫ θ in (-Real.pi)..Real.pi,
          ‖F (circleMap 0 ρ θ) * Complex.exp (-(r : ℂ) * (θ : ℂ) * Complex.I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ θ in (-Real.pi)..Real.pi, E * ‖Complex.exp Δ‖ *
            Real.exp (δ ^ 2 * (ρ / 2 + 7 * ρ ^ 2 / 24)) * (δ * (ρ / 2 + 7 * ρ ^ 2 / 12)) *
              classAngleMajorant r θ := by
          apply intervalIntegral.integral_mono_on hab (hcont.norm.intervalIntegrable _ _)
            (((continuous_classAngleMajorant r).const_mul _).intervalIntegrable _ _) hpoint
      _ = E * ‖Complex.exp Δ‖ * Real.exp (δ ^ 2 * (ρ / 2 + 7 * ρ ^ 2 / 24)) *
            (δ * (ρ / 2 + 7 * ρ ^ 2 / 12)) *
              ∫ θ in (-Real.pi)..Real.pi, classAngleMajorant r θ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ _ := by
          have := integral_classAngleMajorant_le r hrpos'
          rw [← hρdef] at this
          exact mul_le_mul_of_nonneg_left this hM0
  -- The outer arcs are small.
  have hout : Real.exp (-ρ / 32) ≤ A / r := by
    have h16 : Real.exp (-ρ / 16) ≤ A / (r : ℝ) ^ 2 := by
      have := quarticRadius_exp_le hb0 hc0 r (by rw [← hK]; exact hrK)
      rw [← hK, ← hA] at this
      rw [hρdef]
      exact this
    have hsq : Real.exp (-ρ / 32) ^ 2 = Real.exp (-ρ / 16) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hAA : A / (r : ℝ) ^ 2 ≤ (A / r) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (by nlinarith only [hA1]) (by positivity)
    have h2 : Real.exp (-ρ / 32) ^ 2 ≤ (A / r) ^ 2 := by
      rw [hsq]
      exact h16.trans hAA
    exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by positivity) (by norm_num)).mp h2
  have hsum : 72 / (r : ℝ) + 2 * Real.pi ^ 2 * Real.exp (-ρ / 32) ≤ (72 + 32 * A) / r := by
    have hpi : Real.pi ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2
    have hpi2 : 2 * Real.pi ^ 2 ≤ 32 := by linarith only [hpi]
    have := mul_le_mul hpi2 hout (Real.exp_pos _).le (by norm_num)
    have h104 : (72 : ℝ) / r + 32 * (A / r) = (72 + 32 * A) / r := by ring
    linarith only [this, h104]
  have hnorm2 : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hdiff : ‖classWeightedProfileSum r y₁ y₂ y₃ / 2 ^ r - Complex.exp Δ * (c : ℂ)‖ * ρ ^ r ≤
      (2 * Real.pi)⁻¹ * (E * ‖Complex.exp Δ‖ * Real.exp (δ ^ 2 * (ρ / 2 + 7 * ρ ^ 2 / 24)) *
        (δ * (ρ / 2 + 7 * ρ ^ 2 / 12)) * ((72 + 32 * A) / r)) := by
    have h := congrArg norm hcoef
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le, norm_mul,
      hnorm2] at h
    rw [h]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hintegral.trans (mul_le_mul_of_nonneg_left hsum hM0)
  have hρρ : ρ ≤ ρ ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hρ.le hρ1
  have hκ : δ ^ 2 * (ρ / 2 + 7 * ρ ^ 2 / 24) ≤ δ ^ 2 * ρ ^ 2 := by
    have : ρ / 2 + 7 * ρ ^ 2 / 24 ≤ ρ ^ 2 := by linarith only [hρρ, sq_nonneg ρ]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hL : δ * (ρ / 2 + 7 * ρ ^ 2 / 12) ≤ 2 * δ * ρ ^ 2 := by
    have : ρ / 2 + 7 * ρ ^ 2 / 12 ≤ 2 * ρ ^ 2 := by linarith only [hρρ, sq_nonneg ρ]
    calc δ * (ρ / 2 + 7 * ρ ^ 2 / 12) ≤ δ * (2 * ρ ^ 2) := mul_le_mul_of_nonneg_left this hδ
      _ = 2 * δ * ρ ^ 2 := by ring
  have hE : E ≤ 8 * Real.pi * Real.sqrt r * (c * ρ ^ r) := by
    have h := hlowr
    rw [div_le_iff₀ (by positivity)] at h
    linarith only [h]
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hcpos.ne'
  have heq : classWeightedProfileSum r y₁ y₂ y₃ / (classCoefficient r : ℂ) - Complex.exp Δ =
      (classWeightedProfileSum r y₁ y₂ y₃ / 2 ^ r - Complex.exp Δ * (c : ℂ)) / (c : ℂ) := by
    rw [hcc, ← div_div, sub_div, mul_div_cancel_right₀ _ hcC]
  rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg hcpos.le, div_le_iff₀ hcpos]
  have h4 : (2 * Real.pi)⁻¹ * (8 * Real.pi) = 4 := by
    field_simp
    norm_num
  have hEΔ := norm_nonneg (Complex.exp Δ)
  have hB : 0 ≤ (72 + 32 * A) / (r : ℝ) := by positivity
  have st1 : E * ‖Complex.exp Δ‖ ≤ 8 * Real.pi * Real.sqrt r * (c * ρ ^ r) * ‖Complex.exp Δ‖ :=
    mul_le_mul_of_nonneg_right hE hEΔ
  have st2 : E * ‖Complex.exp Δ‖ * Real.exp (δ ^ 2 * (ρ / 2 + 7 * ρ ^ 2 / 24)) ≤
      8 * Real.pi * Real.sqrt r * (c * ρ ^ r) * ‖Complex.exp Δ‖ * Real.exp (δ ^ 2 * ρ ^ 2) :=
    mul_le_mul st1 (Real.exp_le_exp.mpr hκ) (Real.exp_pos _).le (by positivity)
  have st3 : E * ‖Complex.exp Δ‖ * Real.exp (δ ^ 2 * (ρ / 2 + 7 * ρ ^ 2 / 24)) *
      (δ * (ρ / 2 + 7 * ρ ^ 2 / 12)) ≤
      8 * Real.pi * Real.sqrt r * (c * ρ ^ r) * ‖Complex.exp Δ‖ * Real.exp (δ ^ 2 * ρ ^ 2) *
        (2 * δ * ρ ^ 2) :=
    mul_le_mul st2 hL (by positivity) (by positivity)
  have st4 := mul_le_mul_of_nonneg_right st3 hB
  have st5 := mul_le_mul_of_nonneg_left st4 (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
  have hmain : ‖classWeightedProfileSum r y₁ y₂ y₃ / 2 ^ r - Complex.exp Δ * (c : ℂ)‖ * ρ ^ r ≤
      (8 * (72 + 32 * A) * ‖Complex.exp Δ‖ * Real.exp (δ ^ 2 * ρ ^ 2) * δ * ρ ^ 2 /
        Real.sqrt r * c) * ρ ^ r := by
    refine hdiff.trans (st5.trans (le_of_eq ?_))
    calc (2 * Real.pi)⁻¹ * (8 * Real.pi * Real.sqrt r * (c * ρ ^ r) * ‖Complex.exp Δ‖ *
          Real.exp (δ ^ 2 * ρ ^ 2) * (2 * δ * ρ ^ 2) * ((72 + 32 * A) / r))
        = ((2 * Real.pi)⁻¹ * (8 * Real.pi)) * 2 * (72 + 32 * A) *
            (‖Complex.exp Δ‖ * Real.exp (δ ^ 2 * ρ ^ 2) * δ * ρ ^ 2) *
              (Real.sqrt r / r) * c * ρ ^ r := by ring
      _ = _ := by
          rw [h4, Real.sqrt_div_self']
          ring
  exact le_of_mul_le_mul_right hmain hρr

end SymmetricSubgroupAsymptotics
