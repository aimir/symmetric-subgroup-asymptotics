module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.CriticalClassWeights
public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedCoefficientSaddle

@[expose] public section

/-!
# The generating function of the class coefficients

The sum `c̃_R` of the class weights of the critical profiles of rank `R` is the coefficient of
`x^R` in `exp(x + 7x²/6 + x⁴/12)`: it is the rational number `quarticCoefficient 1 (7/6) (1/12) R`
(`classCoefficient_eq_quarticCoefficient`), and `∑ c̃_R z^R = exp(z + 7z²/6 + z⁴/12)` for every
complex `z` (`classCoefficient_complex_hasSum`, `classCoefficient_hasFPowerSeriesAt`).

The class weight of a profile is `2^R` times its weight with the order factor `2^t`, and the
weights with the order factor give the coefficients of `exp(x/2 + 7x²/24 + x⁴/192)`. Replacing
`x` by `2x` gives the exponent `x + 7x²/6 + x⁴/12` (`quarticCoefficient_mul_two_pow`).
-/

set_option autoImplicit false
noncomputable section

namespace SymmetricSubgroupAsymptotics

open OrderMoments

/-- Replacing `x` by `2x` in `exp(αx + βx² + γx⁴)` multiplies the coefficient of `x^r` by
`2^r`. -/
theorem quarticCoefficient_mul_two_pow (α β γ : ℚ) (r : ℕ) :
    quarticCoefficient α β γ r * 2 ^ r = quarticCoefficient (2 * α) (4 * β) (16 * γ) r := by
  unfold quarticCoefficient quarticSummand quarticTerm
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs with h
  · have h4 : (4 : ℚ) ^ b = 2 ^ (2 * b) := by rw [pow_mul]; norm_num
    have h16 : (16 : ℚ) ^ d = 2 ^ (4 * d) := by rw [pow_mul]; norm_num
    rw [← h]
    simp only [mul_pow, h4, h16, pow_add]
    ring
  · rw [zero_mul]

/-- The class coefficient is the coefficient of `x^R` in `exp(x + 7x²/6 + x⁴/12)`. -/
theorem classCoefficient_eq_quarticCoefficient (R : ℕ) :
    classCoefficient R = (quarticCoefficient 1 (7 / 6) (1 / 12) R : ℝ) := by
  rw [classCoefficient_eq, orderProfileCoefficient_eq, weightedCriticalCoefficient, mul_comm]
  have h := quarticCoefficient_mul_two_pow (1 / 2) (1 / 24 + 2 ^ 1 / 8) (2 ^ 1 / 384) R
  have h1 : (2 * (1 / 2) : ℚ) = 1 := by norm_num
  have h2 : (4 * (1 / 24 + 2 ^ 1 / 8) : ℚ) = 7 / 6 := by norm_num
  have h3 : (16 * (2 ^ 1 / 384) : ℚ) = 1 / 12 := by norm_num
  rw [h1, h2, h3] at h
  rw [← h]
  norm_cast

/-- The series of the class coefficients converges to `exp(z + 7z²/6 + z⁴/12)` at every complex
`z`. -/
theorem classCoefficient_complex_hasSum (z : ℂ) :
    HasSum (fun R : ℕ ↦ (classCoefficient R : ℂ) * z ^ R)
      (Complex.exp (z + 7 / 6 * z ^ 2 + 1 / 12 * z ^ 4)) := by
  have h := quarticCoefficient_complex_hasSum 1 (7 / 6) (1 / 12) z
  have hexp : ((1 : ℚ) : ℂ) * z + ((7 / 6 : ℚ) : ℂ) * z ^ 2 + ((1 / 12 : ℚ) : ℂ) * z ^ 4 =
      z + 7 / 6 * z ^ 2 + 1 / 12 * z ^ 4 := by
    push_cast
    ring
  have hf : (fun R : ℕ ↦ (classCoefficient R : ℂ) * z ^ R) =
      fun R ↦ (quarticCoefficient 1 (7 / 6) (1 / 12) R : ℂ) * z ^ R := by
    funext R
    rw [classCoefficient_eq_quarticCoefficient]
    norm_cast
  rw [hf, ← hexp]
  exact h

/-- The class coefficients are the Taylor coefficients of `exp(z + 7z²/6 + z⁴/12)` at `0`. -/
theorem classCoefficient_hasFPowerSeriesAt :
    HasFPowerSeriesAt (fun z : ℂ ↦ Complex.exp (z + 7 / 6 * z ^ 2 + 1 / 12 * z ^ 4))
      (FormalMultilinearSeries.ofScalars ℂ (fun R ↦ (classCoefficient R : ℂ))) 0 := by
  rw [hasFPowerSeriesAt_iff]
  apply Filter.Eventually.of_forall
  intro z
  simpa only [FormalMultilinearSeries.coeff_ofScalars, zero_add, smul_eq_mul, mul_comm]
    using classCoefficient_complex_hasSum z

end SymmetricSubgroupAsymptotics
