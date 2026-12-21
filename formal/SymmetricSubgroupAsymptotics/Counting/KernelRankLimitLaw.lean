module

public import SymmetricSubgroupAsymptotics.Analysis.WeightedProfileSaddle
public import SymmetricSubgroupAsymptotics.Counting.CriticalProfileMoments
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The characteristic function of `d₈ + e₈`

Under the profile weights of rank `r`, the number `t = d₈ + e₈` of orbits with action `D₈` or
`2^{1+4}_+` has the characteristic function `kernelRankCharFun r`. Since
`4t = r - c₂ - 2v₄ + 2d₈`, it is a weighted profile sum (`kernelRankCharFun_eq`). The saddle
estimate `weightedProfileSum_saddle_error` then shows that `t` is asymptotically normal with
variance `ρ²/24`, where `ρ` is the saddle point (`kernelRankCharFun_tendsto`).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology
open Filter

namespace SymmetricSubgroupAsymptotics

/-- The characteristic function of `d₈ + e₈` under the profile weights of rank `r`. -/
def kernelRankCharFun (r : ℕ) (u : ℝ) : ℂ :=
  (∑ p ∈ criticalProfiles r,
    (p.weight : ℂ) * Complex.exp (((u * p.kernelRank : ℝ) : ℂ) * Complex.I)) /
      (criticalCoefficient r : ℂ)

/-- The point `e^{ix}` of the unit circle. -/
def charWeight (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

/-- The change of the exponent that gives the characteristic function of `d₈ + e₈`. -/
def charPerturbation (u ρ : ℝ) : ℂ :=
  weightPerturbation (charWeight (-u / 4)) (charWeight (-u / 2)) (charWeight (u / 2)) ρ

/-- The terms of `charPerturbation u ρ` of degree at most two in `u`. -/
def charMain (u ρ : ℝ) : ℂ :=
  ((u * (ρ ^ 2 / 24 - ρ / 8) : ℝ) : ℂ) * Complex.I - ((u ^ 2 * (ρ ^ 2 / 48 + ρ / 64) : ℝ) : ℂ)

/-- The remainder of the second-order Taylor expansion of `e^{ix}`. -/
def expRemainder (x : ℝ) : ℂ :=
  charWeight x - 1 - (x : ℂ) * Complex.I + (x : ℂ) ^ 2 / 2

theorem charWeight_pow (x : ℝ) (n : ℕ) :
    charWeight x ^ n = Complex.exp (((n * x : ℝ) : ℂ) * Complex.I) := by
  unfold charWeight
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem norm_charWeight_sub_one_le (x : ℝ) : ‖charWeight x - 1‖ ≤ |x| :=
  norm_exp_I_sub_one_le x

theorem kernelRankCharFun_eq (r : ℕ) (u : ℝ) :
    kernelRankCharFun r u = Complex.exp (((u * r / 4 : ℝ) : ℂ) * Complex.I) *
      (weightedProfileSum r (charWeight (-u / 4)) (charWeight (-u / 2)) (charWeight (u / 2)) /
        (criticalCoefficient r : ℂ)) := by
  unfold kernelRankCharFun weightedProfileSum
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have hr := (mem_criticalProfiles r p).mp hp
  rw [charWeight_pow, charWeight_pow, charWeight_pow]
  have key : u * (p.kernelRank : ℝ) =
      u * r / 4 + p.c2 * (-u / 4) + p.v4 * (-u / 2) + p.d8 * (u / 2) := by
    rw [← hr]
    unfold CriticalProfile.kernelRank CriticalProfile.rank
    push_cast
    ring
  rw [key]
  push_cast
  simp only [add_mul, Complex.exp_add]
  ring

theorem norm_exp_charPerturbation_le_one (u ρ : ℝ) (hρ : 0 ≤ ρ) :
    ‖Complex.exp (charPerturbation u ρ)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have h : charPerturbation u ρ = (charWeight (-u / 4) - 1) * ((ρ / 2 : ℝ) : ℂ) +
      (charWeight (-u / 2) - 1) * ((ρ ^ 2 / 24 : ℝ) : ℂ) +
        (charWeight (u / 2) - 1) * ((ρ ^ 2 / 8 : ℝ) : ℂ) := by
    unfold charPerturbation weightPerturbation
    push_cast
    ring
  rw [h]
  simp only [Complex.add_re, Complex.re_mul_ofReal, Complex.sub_re, Complex.one_re, charWeight,
    Complex.exp_ofReal_mul_I_re]
  have h1 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.cos_le_one (-u / 4)))
    (show 0 ≤ ρ / 2 by positivity)
  have h2 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.cos_le_one (-u / 2)))
    (show 0 ≤ ρ ^ 2 / 24 by positivity)
  have h3 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.cos_le_one (u / 2)))
    (show 0 ≤ ρ ^ 2 / 8 by positivity)
  linarith

theorem norm_expRemainder_le (x : ℝ) (hx : |x| ≤ 1) : ‖expRemainder x‖ ≤ 3 * |x| ^ 3 := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp ((x : ℂ) * Complex.I) 3
  have hsum : expRemainder x = Complex.exp ((x : ℂ) * Complex.I) -
      ∑ m ∈ Finset.range 3, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, expRemainder, charWeight]
    simp only [pow_zero, pow_one, Nat.factorial, mul_pow, Complex.I_sq]
    push_cast
    ring
  have hnorm : ‖(x : ℂ) * Complex.I‖ = |x| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hsum]
  rw [hnorm] at h
  have he : Real.exp |x| ≤ 3 := by
    calc Real.exp |x| ≤ Real.exp 1 := Real.exp_le_exp.mpr hx
      _ ≤ 3 := Real.exp_one_lt_three.le
  calc _ ≤ |x| ^ 3 * Real.exp |x| := h
    _ ≤ |x| ^ 3 * 3 := mul_le_mul_of_nonneg_left he (by positivity)
    _ = 3 * |x| ^ 3 := by ring

private theorem norm_real_mul_expRemainder_le {c x : ℝ} (hc : 0 ≤ c) (hx : |x| ≤ 1) :
    ‖(c : ℂ) * expRemainder x‖ ≤ c * (3 * |x| ^ 3) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (norm_expRemainder_le x hx) hc

/-- The perturbation agrees with its quadratic part up to `|u|³ρ²`. -/
theorem norm_charPerturbation_sub_main_le (u ρ : ℝ) (hu : |u| ≤ 1) (hρ : 1 ≤ ρ) :
    ‖charPerturbation u ρ - charMain u ρ‖ ≤ |u| ^ 3 * ρ ^ 2 := by
  have e : ∀ x : ℝ, charWeight x = 1 + (x : ℂ) * Complex.I - (x : ℂ) ^ 2 / 2 + expRemainder x := by
    intro x
    unfold expRemainder
    ring
  have hid : charPerturbation u ρ - charMain u ρ =
      ((ρ / 2 : ℝ) : ℂ) * expRemainder (-u / 4) + ((ρ ^ 2 / 24 : ℝ) : ℂ) * expRemainder (-u / 2) +
        ((ρ ^ 2 / 8 : ℝ) : ℂ) * expRemainder (u / 2) := by
    unfold charPerturbation
    rw [e (-u / 4), e (-u / 2), e (u / 2)]
    unfold weightPerturbation charMain
    push_cast
    ring
  have hρ0 : 0 ≤ ρ := by linarith
  have hx1 : |-u / 4| ≤ 1 := by rw [abs_div, abs_neg]; norm_num; linarith [abs_nonneg u]
  have hx2 : |-u / 2| ≤ 1 := by rw [abs_div, abs_neg]; norm_num; linarith [abs_nonneg u]
  have hx3 : |u / 2| ≤ 1 := by rw [abs_div]; norm_num; linarith [abs_nonneg u]
  have b1 := norm_real_mul_expRemainder_le (show 0 ≤ ρ / 2 by positivity) hx1
  have b2 := norm_real_mul_expRemainder_le (show 0 ≤ ρ ^ 2 / 24 by positivity) hx2
  have b3 := norm_real_mul_expRemainder_le (show 0 ≤ ρ ^ 2 / 8 by positivity) hx3
  have a1 : |-u / 4| = |u| / 4 := by rw [abs_div, abs_neg]; norm_num
  have a2 : |-u / 2| = |u| / 2 := by rw [abs_div, abs_neg]; norm_num
  have a3 : |u / 2| = |u| / 2 := by rw [abs_div]; norm_num
  rw [a1] at b1
  rw [a2] at b2
  rw [a3] at b3
  rw [hid]
  have hU : 0 ≤ |u| ^ 3 := by positivity
  have hρρ : ρ ≤ ρ ^ 2 := by nlinarith
  have hUρ := mul_le_mul_of_nonneg_left hρρ hU
  calc _ ≤ ‖((ρ / 2 : ℝ) : ℂ) * expRemainder (-u / 4)‖ +
        ‖((ρ ^ 2 / 24 : ℝ) : ℂ) * expRemainder (-u / 2)‖ +
          ‖((ρ ^ 2 / 8 : ℝ) : ℂ) * expRemainder (u / 2)‖ := norm_add₃_le
    _ ≤ ρ / 2 * (3 * (|u| / 4) ^ 3) + ρ ^ 2 / 24 * (3 * (|u| / 2) ^ 3) +
          ρ ^ 2 / 8 * (3 * (|u| / 2) ^ 3) := by gcongr
    _ ≤ |u| ^ 3 * ρ ^ 2 := by nlinarith

/-! ### Limits -/

theorem tendsto_saddleRadius_atTop : Tendsto saddleRadius atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (Nat.ceil (b ^ 4) + 1)] with r hr
  have hrpos : 0 < r := by omega
  have hρ := saddleRadius_pos r hrpos
  have hm := saddleMean_saddleRadius r hrpos
  unfold saddleMean at hm
  by_contra hlt
  push Not at hlt
  have hb : 0 < b := lt_trans hρ hlt
  have h4 : saddleRadius r ^ 4 < b ^ 4 := pow_lt_pow_left₀ hlt hρ.le (by norm_num)
  have hceil : b ^ 4 ≤ (Nat.ceil (b ^ 4) : ℝ) := Nat.le_ceil _
  have hr' : (Nat.ceil (b ^ 4) : ℝ) + 1 ≤ r := by exact_mod_cast hr
  have h1 : saddleRadius r < b := hlt
  have hρ2 : saddleRadius r ^ 2 ≤ saddleRadius r ^ 4 + 1 := by nlinarith [sq_nonneg (saddleRadius r ^ 2 - 1)]
  nlinarith

/-- `ρ_r² ≤ √(96 r)`. -/
theorem saddleRadius_sq_le_sqrt (r : ℕ) (hr : 0 < r) :
    saddleRadius r ^ 2 ≤ Real.sqrt (96 * r) := by
  have hρ := saddleRadius_pos r hr
  have hm := saddleMean_saddleRadius r hr
  unfold saddleMean at hm
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (saddleRadius r)]

private theorem tendsto_of_sq_tendsto_zero {f : ℕ → ℝ} (h0 : ∀ᶠ i in atTop, 0 ≤ f i)
    (h : Tendsto (fun i ↦ f i ^ 2) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have hs := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at hs
  apply hs.congr'
  filter_upwards [h0] with i hi
  simp [Function.comp, Real.sqrt_sq hi]

/-- The characteristic function of `d₈ + e₈`, centered at `a` and scaled by `τ`, tends to the
characteristic function of a standard normal variable when `24τ² ∼ ρ²` and the center is within
a bounded distance of `r/4 + ρ²/24 - ρ/8`. -/
theorem kernelRankCharFun_tendsto (s : ℝ) (r : ℕ → ℕ) (τ a : ℕ → ℝ)
    (hr : Tendsto r atTop atTop) (hτ0 : ∀ᶠ i in atTop, 0 < τ i)
    (hτ : Tendsto (fun i ↦ saddleRadius (r i) ^ 2 / (24 * τ i ^ 2)) atTop (𝓝 1))
    (ha : ∃ K : ℝ, ∀ᶠ i in atTop,
      |(r i : ℝ) / 4 + saddleRadius (r i) ^ 2 / 24 - saddleRadius (r i) / 8 - a i| ≤ K) :
    Tendsto (fun i ↦ Complex.exp (((-(s / τ i * a i) : ℝ) : ℂ) * Complex.I) *
      kernelRankCharFun (r i) (s / τ i)) atTop (𝓝 (Complex.exp ((-(s ^ 2 / 2) : ℝ) : ℂ))) := by
  obtain ⟨C, hC, N, hN, hsad⟩ := weightedProfileSum_saddle_error
  obtain ⟨K, hK⟩ := ha
  have hrN := hr.eventually_ge_atTop N
  have hr1 := hr.eventually_ge_atTop 1
  have hρ : Tendsto (fun i ↦ saddleRadius (r i)) atTop atTop := tendsto_saddleRadius_atTop.comp hr
  have hρ1 := hρ.eventually_ge_atTop 1
  have hρ2 : Tendsto (fun i ↦ saddleRadius (r i) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp hρ
  -- `u² ρ² → 24 s²`
  have huρ : Tendsto (fun i ↦ (s / τ i) ^ 2 * saddleRadius (r i) ^ 2) atTop (𝓝 (24 * s ^ 2)) := by
    have h := hτ.const_mul (24 * s ^ 2)
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [hτ0] with i hi
    field_simp
  -- `u → 0`
  have hu2 : Tendsto (fun i ↦ (s / τ i) ^ 2) atTop (𝓝 0) := by
    have h := huρ.mul (tendsto_inv_atTop_zero.comp hρ2)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hρ1] with i hi
    have : saddleRadius (r i) ≠ 0 := by linarith
    simp only [Function.comp]
    field_simp
  have habs : Tendsto (fun i ↦ |s / τ i|) atTop (𝓝 0) :=
    tendsto_of_sq_tendsto_zero (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by simpa only [sq_abs] using hu2)
  have hu : Tendsto (fun i ↦ s / τ i) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr habs
  -- `u² ρ → 0`
  have huρ1 : Tendsto (fun i ↦ (s / τ i) ^ 2 * saddleRadius (r i)) atTop (𝓝 0) := by
    have h := huρ.mul (tendsto_inv_atTop_zero.comp hρ)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hρ1] with i hi
    have : saddleRadius (r i) ≠ 0 := by linarith
    simp only [Function.comp]
    field_simp
  -- `|u|³ ρ² → 0`
  have huρ3 : Tendsto (fun i ↦ |s / τ i| ^ 3 * saddleRadius (r i) ^ 2) atTop (𝓝 0) := by
    have h := habs.mul huρ
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards with i
    rw [show |s / τ i| ^ 3 = |s / τ i| * (s / τ i) ^ 2 by rw [← sq_abs]; ring]
    ring
  -- `ρ²/r → 0`
  have hρr : Tendsto (fun i ↦ saddleRadius (r i) ^ 2 / r i) atTop (𝓝 0) := by
    have hsq : Tendsto (fun i ↦ Real.sqrt 96 / Real.sqrt (r i)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop).comp hr))
    apply squeeze_zero' (Eventually.of_forall fun i ↦ by positivity) _ hsq
    filter_upwards [hr1] with i hi
    have hipos : (0 : ℝ) < r i := by exact_mod_cast hi
    have h := saddleRadius_sq_le_sqrt (r i) hi
    rw [Real.sqrt_mul (by norm_num)] at h
    rw [div_le_div_iff₀ hipos (Real.sqrt_pos.mpr hipos)]
    have hs := Real.mul_self_sqrt hipos.le
    calc saddleRadius (r i) ^ 2 * Real.sqrt (r i)
        ≤ Real.sqrt 96 * Real.sqrt (r i) * Real.sqrt (r i) :=
          mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
      _ = Real.sqrt 96 * (r i) := by rw [mul_assoc, hs]
  -- `|u| ρ² / √r → 0`
  have hsadd : Tendsto (fun i ↦ |s / τ i| * saddleRadius (r i) ^ 2 / Real.sqrt (r i)) atTop
      (𝓝 0) := by
    apply tendsto_of_sq_tendsto_zero (Eventually.of_forall fun i ↦ by positivity)
    have h := huρ.mul hρr
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hr1] with i hi
    have hipos : (0 : ℝ) < r i := by exact_mod_cast hi
    have e1 : (|s / τ i| * saddleRadius (r i) ^ 2 / Real.sqrt (r i)) ^ 2 =
        (s / τ i) ^ 2 * saddleRadius (r i) ^ 4 / (r i) := by
      rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt hipos.le]
      ring
    rw [e1]
    ring
  -- The centered exponent.
  set E : ℕ → ℂ := fun i ↦ (((s / τ i) * ((r i : ℝ) / 4 + saddleRadius (r i) ^ 2 / 24 -
      saddleRadius (r i) / 8 - a i) : ℝ) : ℂ) * Complex.I -
    (((s / τ i) ^ 2 * saddleRadius (r i) ^ 2 / 48 : ℝ) : ℂ) -
    (((s / τ i) ^ 2 * saddleRadius (r i) / 64 : ℝ) : ℂ) +
    (charPerturbation (s / τ i) (saddleRadius (r i)) - charMain (s / τ i) (saddleRadius (r i)))
    with hE
  have hcenter : Tendsto (fun i ↦ (s / τ i) * ((r i : ℝ) / 4 + saddleRadius (r i) ^ 2 / 24 -
      saddleRadius (r i) / 8 - a i)) atTop (𝓝 0) := by
    have hb : Tendsto (fun i ↦ |s / τ i| * K) atTop (𝓝 0) := by
      simpa using habs.mul_const K
    apply squeeze_zero_norm' _ hb
    filter_upwards [hK] with i hi
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
  have hrem : Tendsto (fun i ↦ charPerturbation (s / τ i) (saddleRadius (r i)) -
      charMain (s / τ i) (saddleRadius (r i))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ huρ3
    filter_upwards [hρ1, (tendsto_order.mp habs).2 1 one_pos] with i hi hui
    exact norm_charPerturbation_sub_main_le _ _ hui.le hi
  have hEt : Tendsto E atTop (𝓝 ((-(s ^ 2 / 2) : ℝ) : ℂ)) := by
    have h1 := (hcenter.ofReal).mul_const Complex.I
    have h2 := (huρ.div_const 48).ofReal
    have h3 := (huρ1.div_const 64).ofReal
    have h := ((h1.sub h2).sub h3).add hrem
    have hlim : ((0 : ℝ) : ℂ) * Complex.I - ((24 * s ^ 2 / 48 : ℝ) : ℂ) - ((0 / 64 : ℝ) : ℂ) + 0 =
        ((-(s ^ 2 / 2) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hlim] at h
    apply h.congr'
    filter_upwards with i
    simp only [hE]
  -- The decomposition.
  set err : ℕ → ℂ := fun i ↦
    weightedProfileSum (r i) (charWeight (-(s / τ i) / 4)) (charWeight (-(s / τ i) / 2))
      (charWeight (s / τ i / 2)) / (criticalCoefficient (r i) : ℂ) -
      Complex.exp (charPerturbation (s / τ i) (saddleRadius (r i))) with herr
  have hdecomp : ∀ i, Complex.exp (((-(s / τ i * a i) : ℝ) : ℂ) * Complex.I) *
      kernelRankCharFun (r i) (s / τ i) = Complex.exp (E i) +
        Complex.exp (((-(s / τ i * a i) + s / τ i * r i / 4 : ℝ) : ℂ) * Complex.I) * err i := by
    intro i
    rw [kernelRankCharFun_eq]
    have hW : weightedProfileSum (r i) (charWeight (-(s / τ i) / 4)) (charWeight (-(s / τ i) / 2))
        (charWeight (s / τ i / 2)) / (criticalCoefficient (r i) : ℂ) =
        Complex.exp (charPerturbation (s / τ i) (saddleRadius (r i))) + err i := by
      simp only [herr]
      ring
    rw [hW]
    have hexp : E i = ((-(s / τ i * a i) + s / τ i * r i / 4 : ℝ) : ℂ) * Complex.I +
        charPerturbation (s / τ i) (saddleRadius (r i)) := by
      simp only [hE, charMain]
      push_cast
      ring
    rw [hexp, Complex.exp_add]
    push_cast
    rw [show ((-(↑s / ↑(τ i) * ↑(a i)) + ↑s / ↑(τ i) * ↑(r i) / 4) * Complex.I : ℂ) =
      (-(↑s / ↑(τ i) * ↑(a i))) * Complex.I + ↑s / ↑(τ i) * ↑(r i) / 4 * Complex.I by ring,
      Complex.exp_add]
    ring
  -- The error term tends to zero.
  have herrt : Tendsto (fun i ↦
      Complex.exp (((-(s / τ i * a i) + s / τ i * r i / 4 : ℝ) : ℂ) * Complex.I) * err i) atTop
      (𝓝 0) := by
    have hexpb : Tendsto (fun i ↦ Real.exp ((|s / τ i| / 2) ^ 2 * saddleRadius (r i) ^ 2)) atTop
        (𝓝 (Real.exp (24 * s ^ 2 / 4))) := by
      apply (Real.continuous_exp.tendsto _).comp
      have h := huρ.div_const 4
      apply h.congr'
      filter_upwards with i
      rw [div_pow |s / τ i|, sq_abs]
      ring
    have hb := (hexpb.mul hsadd).const_mul (C / 2)
    rw [mul_zero, mul_zero] at hb
    apply squeeze_zero_norm' _ hb
    filter_upwards [hrN] with i hi
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hδ : 0 ≤ |s / τ i| / 2 := by positivity
    have h1 : ‖charWeight (-(s / τ i) / 4) - 1‖ ≤ |s / τ i| / 2 := by
      refine (norm_charWeight_sub_one_le _).trans ?_
      rw [abs_div, abs_neg]
      norm_num
      linarith [abs_nonneg (s / τ i)]
    have h2 : ‖charWeight (-(s / τ i) / 2) - 1‖ ≤ |s / τ i| / 2 := by
      refine (norm_charWeight_sub_one_le _).trans ?_
      rw [abs_div, abs_neg]
      norm_num
    have h3 : ‖charWeight (s / τ i / 2) - 1‖ ≤ |s / τ i| / 2 := by
      refine (norm_charWeight_sub_one_le _).trans ?_
      rw [abs_div]
      norm_num
    have hs := hsad (r i) hi _ _ _ _ hδ h1 h2 h3
    have hone := norm_exp_charPerturbation_le_one (s / τ i) (saddleRadius (r i))
      (saddleRadius_pos (r i) (lt_of_lt_of_le hN hi)).le
    change ‖err i‖ ≤ _
    simp only [herr]
    refine hs.trans ?_
    have hX : 0 ≤ Real.exp ((|s / τ i| / 2) ^ 2 * saddleRadius (r i) ^ 2) * (|s / τ i| / 2) *
        saddleRadius (r i) ^ 2 / Real.sqrt (r i) := by positivity
    calc C * ‖Complex.exp (weightPerturbation (charWeight (-(s / τ i) / 4))
          (charWeight (-(s / τ i) / 2)) (charWeight (s / τ i / 2)) (saddleRadius (r i)))‖ *
          Real.exp ((|s / τ i| / 2) ^ 2 * saddleRadius (r i) ^ 2) * (|s / τ i| / 2) *
            saddleRadius (r i) ^ 2 / Real.sqrt (r i)
        = C * ‖Complex.exp (charPerturbation (s / τ i) (saddleRadius (r i)))‖ *
            (Real.exp ((|s / τ i| / 2) ^ 2 * saddleRadius (r i) ^ 2) * (|s / τ i| / 2) *
              saddleRadius (r i) ^ 2 / Real.sqrt (r i)) := by
          unfold charPerturbation
          ring
      _ ≤ C * 1 * (Real.exp ((|s / τ i| / 2) ^ 2 * saddleRadius (r i) ^ 2) * (|s / τ i| / 2) *
              saddleRadius (r i) ^ 2 / Real.sqrt (r i)) := by gcongr
      _ = C / 2 * (Real.exp ((|s / τ i| / 2) ^ 2 * saddleRadius (r i) ^ 2) *
            (|s / τ i| * saddleRadius (r i) ^ 2 / Real.sqrt (r i))) := by ring
  have hmain := ((Complex.continuous_exp.tendsto _).comp hEt).add herrt
  rw [add_zero] at hmain
  exact hmain.congr' (Eventually.of_forall fun i ↦ (hdecomp i).symm)

end SymmetricSubgroupAsymptotics
