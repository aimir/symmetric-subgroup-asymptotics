module

public import SymmetricSubgroupAsymptotics.Analysis.WeightedProfileSaddle
public import SymmetricSubgroupAsymptotics.OrderMoments.QuarticSaddleIntegral
public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedBenchmark

@[expose] public section

/-!
# The weighted parity coefficient at its saddle

The coefficients `quarticCoefficient α β γ r` are those of `exp(αz + βz² + γz⁴)`
(`quarticCoefficient_complex_hasSum`). For `b_s = 1/24 + 2^s/8`, `c_s = 2^s/384` and
`κ_s = 3^s/6`, the weighted parity coefficient `C_r(s) + ε κ_s C_{r-1}(s)` is the coefficient of
`z^r` in `(1 + κ_s z)^ε exp(z/2 + b_s z² + c_s z⁴)`. Cauchy's formula on the circle through the
saddle `ρ` gives
`C_r(s) + ε κ_s C_{r-1}(s) = (1 + κ_s ρ)^ε e^{P(ρ)} / (ρ^r √(2π V(ρ))) · I`,
where `I` is the normalized saddle integral (`weightedParityCoefficient_eq_saddle`), which is
`1 + O(1/r)`.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-! ### The coefficients of `exp(αz + βz² + γz⁴)` -/

private def tripleDegree (t : (ℕ × ℕ) × ℕ) : ℕ := t.1.1 + 2 * t.1.2 + 4 * t.2

private def tripleTerm (α β γ : ℂ) (z : ℂ) (t : (ℕ × ℕ) × ℕ) : ℂ :=
  ((α * z) ^ t.1.1 / (t.1.1.factorial : ℂ)) *
    ((β * z ^ 2) ^ t.1.2 / (t.1.2.factorial : ℂ)) *
      ((γ * z ^ 4) ^ t.2 / (t.2.factorial : ℂ))

set_option maxHeartbeats 1000000 in
private theorem triple_hasSum (α β γ z : ℂ) :
    HasSum (tripleTerm α β γ z) (Complex.exp (α * z + β * z ^ 2 + γ * z ^ 4)) := by
  let A : ℕ → ℂ := fun n ↦ (α * z) ^ n / (n.factorial : ℂ)
  let B : ℕ → ℂ := fun n ↦ (β * z ^ 2) ^ n / (n.factorial : ℂ)
  let D : ℕ → ℂ := fun n ↦ (γ * z ^ 4) ^ n / (n.factorial : ℂ)
  have hA : HasSum A (Complex.exp (α * z)) := by
    simpa only [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (α * z)
  have hB : HasSum B (Complex.exp (β * z ^ 2)) := by
    simpa only [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (β * z ^ 2)
  have hD : HasSum D (Complex.exp (γ * z ^ 4)) := by
    simpa only [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (γ * z ^ 4)
  have hAn : Summable (fun n ↦ ‖A n‖) := NormedSpace.norm_expSeries_div_summable (α * z)
  have hBn : Summable (fun n ↦ ‖B n‖) := NormedSpace.norm_expSeries_div_summable (β * z ^ 2)
  have hDn : Summable (fun n ↦ ‖D n‖) := NormedSpace.norm_expSeries_div_summable (γ * z ^ 4)
  have hAB : HasSum (fun t : ℕ × ℕ ↦ A t.1 * B t.2)
      (Complex.exp (α * z) * Complex.exp (β * z ^ 2)) :=
    HasSum.mul (f := A) (g := B) (s := Complex.exp (α * z))
      (t := Complex.exp (β * z ^ 2)) hA hB
      (summable_mul_of_summable_norm (f := A) (g := B) hAn hBn)
  have hABn : Summable (fun t : ℕ × ℕ ↦ ‖A t.1 * B t.2‖) := hAn.mul_norm hBn
  have hABD : HasSum (fun t : (ℕ × ℕ) × ℕ ↦ (A t.1.1 * B t.1.2) * D t.2)
      ((Complex.exp (α * z) * Complex.exp (β * z ^ 2)) * Complex.exp (γ * z ^ 4)) :=
    HasSum.mul (f := fun t : ℕ × ℕ ↦ A t.1 * B t.2) (g := D)
      (s := Complex.exp (α * z) * Complex.exp (β * z ^ 2))
      (t := Complex.exp (γ * z ^ 4)) hAB hD (summable_mul_of_summable_norm
        (f := fun t : ℕ × ℕ ↦ A t.1 * B t.2) (g := D) hABn hDn)
  change HasSum (tripleTerm α β γ z) _ at hABD
  simpa only [← Complex.exp_add] using hABD

private theorem triple_fibre (α β γ : ℚ) (z : ℂ) (r : ℕ) :
    (∑' t : tripleDegree ⁻¹' {r}, tripleTerm (α : ℂ) (β : ℂ) (γ : ℂ) z t) =
      (quarticCoefficient α β γ r : ℂ) * z ^ r := by
  classical
  rw [tsum_subtype]
  let B := (Finset.range (r + 1) ×ˢ Finset.range (r + 1)) ×ˢ Finset.range (r + 1)
  have hfinite : (∑' t, (tripleDegree ⁻¹' {r}).indicator
      (tripleTerm (α : ℂ) (β : ℂ) (γ : ℂ) z) t) =
      ∑ t ∈ B, (tripleDegree ⁻¹' {r}).indicator (tripleTerm (α : ℂ) (β : ℂ) (γ : ℂ) z) t := by
    apply tsum_eq_sum
    intro t ht
    apply Set.indicator_of_notMem
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    intro hd
    apply ht
    simp only [B, Finset.mem_product, Finset.mem_range]
    dsimp [tripleDegree] at hd
    omega
  rw [hfinite]
  simp only [B, Finset.sum_product]
  unfold quarticCoefficient quarticSummand quarticTerm
  push_cast
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro d _
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, tripleDegree,
    tripleTerm]
  split_ifs with hdegree
  · push_cast
    rw [← hdegree]
    simp only [pow_add, pow_mul, mul_pow, div_pow]
    field_simp
  · simp

/-- The coefficient series of `exp(αz + βz² + γz⁴)`. -/
theorem quarticCoefficient_complex_hasSum (α β γ : ℚ) (z : ℂ) :
    HasSum (fun r : ℕ ↦ (quarticCoefficient α β γ r : ℂ) * z ^ r)
      (Complex.exp ((α : ℂ) * z + (β : ℂ) * z ^ 2 + (γ : ℂ) * z ^ 4)) := by
  have h := (triple_hasSum (α : ℂ) (β : ℂ) (γ : ℂ) z).tsum_fiberwise tripleDegree
  simpa only [triple_fibre] using h

/-! ### The weighted parameters -/

/-- `b_s = 1/24 + 2^s/8`. -/
def weightedQuadratic (s : ℕ) : ℝ := 1 / 24 + 2 ^ s / 8

/-- `c_s = 2^s/384`. -/
def weightedQuartic (s : ℕ) : ℝ := 2 ^ s / 384

/-- `κ_s = 3^s/6`. -/
def weightedShift (s : ℕ) : ℝ := 3 ^ s / 6

theorem weightedQuadratic_pos (s : ℕ) : 0 < weightedQuadratic s := by
  unfold weightedQuadratic; positivity

theorem weightedQuartic_pos (s : ℕ) : 0 < weightedQuartic s := by
  unfold weightedQuartic; positivity

theorem weightedShift_pos (s : ℕ) : 0 < weightedShift s := by
  unfold weightedShift; positivity

/-- The saddle radius of `C_r(s)`. -/
def weightedRadius (s r : ℕ) : ℝ := quarticRadius (weightedQuadratic s) (weightedQuartic s) r

/-- The amplitude of `(1 + κ_s z)^ε` on the circle of radius `ρ`. -/
def weightedAmplitude (s ε : ℕ) (ρ : ℝ) : ℝ :=
  if ε = 0 then 0 else weightedShift s * ρ / (1 + weightedShift s * ρ)

theorem weightedAmplitude_mem (s ε : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ weightedAmplitude s ε ρ ∧ weightedAmplitude s ε ρ ≤ 1 := by
  unfold weightedAmplitude
  have hκ := (weightedShift_pos s).le
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · constructor
    · positivity
    · exact (div_le_one (by positivity)).mpr (by linarith)

private theorem weighted_exponent (s : ℕ) (z : ℂ) :
    (((1 / 2 : ℚ) : ℂ) * z + ((1 / 24 + 2 ^ s / 8 : ℚ) : ℂ) * z ^ 2 +
      ((2 ^ s / 384 : ℚ) : ℂ) * z ^ 4) =
      quarticComplexPolynomial (weightedQuadratic s) (weightedQuartic s) z := by
  unfold quarticComplexPolynomial weightedQuadratic weightedQuartic
  push_cast
  ring

theorem weightedCriticalCoefficient_complex_hasSum (s : ℕ) (z : ℂ) :
    HasSum (fun r : ℕ ↦ (weightedCriticalCoefficient s r : ℂ) * z ^ r)
      (Complex.exp (quarticComplexPolynomial (weightedQuadratic s) (weightedQuartic s) z)) := by
  rw [← weighted_exponent]
  exact quarticCoefficient_complex_hasSum _ _ _ z

private theorem shifted_weighted_hasSum (s : ℕ) (z : ℂ) :
    HasSum (fun r : ℕ ↦
      (if 0 < r then (3 ^ s * weightedCriticalCoefficient s (r - 1) / 6 : ℚ) else 0 : ℂ) *
        z ^ r)
      (((weightedShift s : ℝ) : ℂ) * z *
        Complex.exp (quarticComplexPolynomial (weightedQuadratic s) (weightedQuartic s) z)) := by
  have h := (weightedCriticalCoefficient_complex_hasSum s z).mul_left
    (((weightedShift s : ℝ) : ℂ) * z)
  have hshift : HasSum (fun r : ℕ ↦
      (if 0 < r + 1 then (3 ^ s * weightedCriticalCoefficient s (r + 1 - 1) / 6 : ℚ) else 0 : ℂ) *
        z ^ (r + 1))
      (((weightedShift s : ℝ) : ℂ) * z *
        Complex.exp (quarticComplexPolynomial (weightedQuadratic s) (weightedQuartic s) z)) := by
    refine h.congr_fun fun r ↦ ?_
    simp only [Nat.zero_lt_succ, ite_true, Nat.add_sub_cancel, pow_succ, weightedShift]
    push_cast
    ring
  have hbase := (hasSum_nat_add_iff (f := fun r : ℕ ↦
    (if 0 < r then (3 ^ s * weightedCriticalCoefficient s (r - 1) / 6 : ℚ) else 0 : ℂ) *
      z ^ r) 1).mp hshift
  simpa only [Finset.sum_range_one, Nat.lt_irrefl, ite_false, zero_mul, add_zero] using hbase

/-- `C_r(s) + ε κ_s C_{r-1}(s)` is the coefficient of `z^r` in
`(1 + κ_s z)^ε exp(z/2 + b_s z² + c_s z⁴)`. -/
theorem weightedParityCoefficient_complex_hasSum (s ε : ℕ) (hε : ε ≤ 1) (z : ℂ) :
    HasSum (fun r : ℕ ↦ (weightedParityCoefficient s ε r : ℂ) * z ^ r)
      ((1 + ((weightedShift s : ℝ) : ℂ) * z) ^ ε *
        Complex.exp (quarticComplexPolynomial (weightedQuadratic s) (weightedQuartic s) z)) := by
  interval_cases ε
  · simpa [weightedParityCoefficient] using weightedCriticalCoefficient_complex_hasSum s z
  · have h := (weightedCriticalCoefficient_complex_hasSum s z).add (shifted_weighted_hasSum s z)
    convert h using 1
    · funext r
      by_cases hr : 0 < r <;> simp [weightedParityCoefficient, hr]
      ring
    · simp [add_mul]

/-- Cauchy's formula on the saddle circle, with the integrand reduced to the real kernel. -/
theorem weightedParityCoefficient_saddle_integral (s ε r : ℕ) (hε : ε ≤ 1) (hr : 0 < r) :
    (weightedParityCoefficient s ε r : ℝ) * weightedRadius s r ^ r =
      ((1 + weightedShift s * weightedRadius s r) ^ ε *
          Real.exp (quarticPolynomial (weightedQuadratic s) (weightedQuartic s)
            (weightedRadius s r))) / (2 * Real.pi) *
        ∫ θ in (-Real.pi)..Real.pi,
          quarticRealKernel (weightedQuadratic s) (weightedQuartic s) (weightedRadius s r)
            (weightedAmplitude s ε (weightedRadius s r)) θ := by
  set b := weightedQuadratic s
  set c := weightedQuartic s
  set κ := weightedShift s
  set ρ := weightedRadius s r
  have hb : 0 ≤ b := (weightedQuadratic_pos s).le
  have hc : 0 ≤ c := (weightedQuartic_pos s).le
  have hκ : 0 ≤ κ := (weightedShift_pos s).le
  have hρ : 0 < ρ := quarticRadius_pos hb hc r hr
  have hmean : quarticMean b c ρ = (r : ℝ) := quarticMean_quarticRadius hb hc r hr
  let F : ℂ → ℂ := fun z ↦ (1 + (κ : ℂ) * z) ^ ε *
    Complex.exp (quarticComplexPolynomial b c z)
  have hF : Differentiable ℂ F := by
    dsimp [F]
    unfold quarticComplexPolynomial
    fun_prop
  have hc' := coefficient_angular_of_hasSum hF
    (fun z ↦ weightedParityCoefficient_complex_hasSum s ε hε z) r hρ
  let f : ℝ → ℂ := fun θ ↦ F (circleMap 0 ρ θ) *
    Complex.exp (-(r : ℂ) * (θ : ℂ) * Complex.I)
  have hf : Continuous f := by
    dsimp [f, F]
    unfold quarticComplexPolynomial
    fun_prop
  have hi : IntervalIntegrable f MeasureTheory.volume (-Real.pi) Real.pi :=
    hf.intervalIntegrable _ _
  change (weightedParityCoefficient s ε r : ℂ) * (ρ : ℂ) ^ r =
    (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, f θ at hc'
  have hcre : (weightedParityCoefficient s ε r : ℝ) * ρ ^ r =
      (2 * Real.pi)⁻¹ * (∫ θ in (-Real.pi)..Real.pi, f θ).re := by
    have h := congrArg Complex.re hc'
    simpa only [← Complex.ofReal_ratCast, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using h
  have hre : ∀ θ : ℝ, (f θ).re =
      ((1 + κ * ρ) ^ ε * Real.exp (quarticPolynomial b c ρ)) *
        quarticRealKernel b c ρ (weightedAmplitude s ε ρ) θ := by
    intro θ
    have h := quartic_integrand_re (b := b) (c := c) ρ θ κ hρ.le hκ ε hε
    rw [hmean] at h
    simpa only [Complex.ofReal_natCast, f, F, weightedAmplitude] using h
  have hri : (∫ θ in (-Real.pi)..Real.pi, f θ).re =
      ∫ θ in (-Real.pi)..Real.pi, (f θ).re := by
    exact (Complex.reCLM.intervalIntegral_comp_comm hi).symm
  rw [hri] at hcre
  simp_rw [hre] at hcre
  rw [intervalIntegral.integral_const_mul] at hcre
  rw [hcre]
  ring

/-- The weighted parity coefficient as the saddle main term times the normalized integral. -/
theorem weightedParityCoefficient_eq_saddle (s ε r : ℕ) (hε : ε ≤ 1) (hr : 0 < r) :
    (weightedParityCoefficient s ε r : ℝ) =
      (1 + weightedShift s * weightedRadius s r) ^ ε *
          Real.exp (quarticPolynomial (weightedQuadratic s) (weightedQuartic s)
            (weightedRadius s r)) /
        (weightedRadius s r ^ r * Real.sqrt (2 * Real.pi *
          quarticVariance (weightedQuadratic s) (weightedQuartic s) (weightedRadius s r))) *
        normalizedQuarticIntegral (weightedQuadratic s) (weightedQuartic s) (weightedRadius s r)
          (weightedAmplitude s ε (weightedRadius s r)) := by
  have hb := (weightedQuadratic_pos s).le
  have hc := (weightedQuartic_pos s).le
  have hρ : 0 < weightedRadius s r := quarticRadius_pos hb hc r hr
  have hV := quarticVariance_pos hb hc hρ
  have h := weightedParityCoefficient_saddle_integral s ε r hε hr
  have hρr : 0 < weightedRadius s r ^ r := pow_pos hρ r
  have hsq : 0 < Real.sqrt (2 * Real.pi *
      quarticVariance (weightedQuadratic s) (weightedQuartic s) (weightedRadius s r)) :=
    Real.sqrt_pos.mpr (by positivity)
  unfold normalizedQuarticIntegral
  set A := (1 + weightedShift s * weightedRadius s r) ^ ε *
    Real.exp (quarticPolynomial (weightedQuadratic s) (weightedQuartic s) (weightedRadius s r))
  set I := ∫ θ in (-Real.pi)..Real.pi,
    quarticRealKernel (weightedQuadratic s) (weightedQuartic s) (weightedRadius s r)
      (weightedAmplitude s ε (weightedRadius s r)) θ
  have hP : (weightedParityCoefficient s ε r : ℝ) =
      A / (2 * Real.pi) * I / weightedRadius s r ^ r := by
    rw [← h]
    field_simp
  rw [hP]
  field_simp

end SymmetricSubgroupAsymptotics.OrderMoments
