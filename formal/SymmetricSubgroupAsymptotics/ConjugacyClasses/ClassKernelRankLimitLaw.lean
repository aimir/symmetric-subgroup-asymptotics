module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassProfileSaddle
public import SymmetricSubgroupAsymptotics.Counting.KernelRankLimitLaw

@[expose] public section

/-!
# The class characteristic function of `d₈ + e₈`

Under the class weights of rank `r`, the number `t = d₈ + e₈` of orbits with action `D₈` or
`2^{1+4}_+` has the characteristic function `classKernelRankCharFun r`. Since
`4t = r - c₂ - 2v₄ + 2d₈`, it is a class profile sum with weights (`classKernelRankCharFun_eq`).
The saddle estimate `classWeightedProfileSum_saddle_error` then shows that `t` is asymptotically
normal with mean `r/4 + 5ρ²/48 - ρ/8 + O(1)` and variance `7ρ²/96`, where `ρ` is the saddle point
of `exp(x/2 + 7x²/24 + x⁴/192)` (`classKernelRankCharFun_tendsto`).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology
open Filter

namespace SymmetricSubgroupAsymptotics

open OrderMoments

/-- The characteristic function of `d₈ + e₈` under the class weights of rank `r`. -/
def classKernelRankCharFun (r : ℕ) (u : ℝ) : ℂ :=
  (∑ p ∈ criticalProfiles r,
    (p.classWeight : ℂ) * Complex.exp (((u * p.kernelRank : ℝ) : ℂ) * Complex.I)) /
      (classCoefficient r : ℂ)

/-- The change of the exponent that gives the class characteristic function of `d₈ + e₈`. -/
def classCharPerturbation (u ρ : ℝ) : ℂ :=
  classWeightPerturbation (charWeight (-u / 4)) (charWeight (-u / 2)) (charWeight (u / 2)) ρ

/-- The terms of `classCharPerturbation u ρ` of degree at most two in `u`. -/
def classCharMain (u ρ : ℝ) : ℂ :=
  ((u * (5 * ρ ^ 2 / 48 - ρ / 8) : ℝ) : ℂ) * Complex.I -
    ((u ^ 2 * (7 * ρ ^ 2 / 192 + ρ / 64) : ℝ) : ℂ)

theorem classKernelRankCharFun_eq (r : ℕ) (u : ℝ) :
    classKernelRankCharFun r u = Complex.exp (((u * r / 4 : ℝ) : ℂ) * Complex.I) *
      (classWeightedProfileSum r (charWeight (-u / 4)) (charWeight (-u / 2))
        (charWeight (u / 2)) / (classCoefficient r : ℂ)) := by
  unfold classKernelRankCharFun classWeightedProfileSum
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

theorem norm_exp_classCharPerturbation_le_one (u ρ : ℝ) (hρ : 0 ≤ ρ) :
    ‖Complex.exp (classCharPerturbation u ρ)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have h : classCharPerturbation u ρ = (charWeight (-u / 4) - 1) * ((ρ / 2 : ℝ) : ℂ) +
      (charWeight (-u / 2) - 1) * ((ρ ^ 2 / 24 : ℝ) : ℂ) +
        (charWeight (u / 2) - 1) * ((ρ ^ 2 / 4 : ℝ) : ℂ) := by
    unfold classCharPerturbation classWeightPerturbation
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
    (show 0 ≤ ρ ^ 2 / 4 by positivity)
  linarith

private theorem class_norm_real_mul_expRemainder_le {c x : ℝ} (hc : 0 ≤ c) (hx : |x| ≤ 1) :
    ‖(c : ℂ) * expRemainder x‖ ≤ c * (3 * |x| ^ 3) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (norm_expRemainder_le x hx) hc

/-- The perturbation agrees with its quadratic part up to `|u|³ρ²`. -/
theorem norm_classCharPerturbation_sub_main_le (u ρ : ℝ) (hu : |u| ≤ 1) (hρ : 1 ≤ ρ) :
    ‖classCharPerturbation u ρ - classCharMain u ρ‖ ≤ |u| ^ 3 * ρ ^ 2 := by
  have e : ∀ x : ℝ, charWeight x = 1 + (x : ℂ) * Complex.I - (x : ℂ) ^ 2 / 2 + expRemainder x := by
    intro x
    unfold expRemainder
    ring
  have hid : classCharPerturbation u ρ - classCharMain u ρ =
      ((ρ / 2 : ℝ) : ℂ) * expRemainder (-u / 4) + ((ρ ^ 2 / 24 : ℝ) : ℂ) * expRemainder (-u / 2) +
        ((ρ ^ 2 / 4 : ℝ) : ℂ) * expRemainder (u / 2) := by
    unfold classCharPerturbation
    rw [e (-u / 4), e (-u / 2), e (u / 2)]
    unfold classWeightPerturbation classCharMain
    push_cast
    ring
  have hρ0 : 0 ≤ ρ := by linarith
  have hx1 : |-u / 4| ≤ 1 := by rw [abs_div, abs_neg]; norm_num; linarith [abs_nonneg u]
  have hx2 : |-u / 2| ≤ 1 := by rw [abs_div, abs_neg]; norm_num; linarith [abs_nonneg u]
  have hx3 : |u / 2| ≤ 1 := by rw [abs_div]; norm_num; linarith [abs_nonneg u]
  have b1 := class_norm_real_mul_expRemainder_le (show 0 ≤ ρ / 2 by positivity) hx1
  have b2 := class_norm_real_mul_expRemainder_le (show 0 ≤ ρ ^ 2 / 24 by positivity) hx2
  have b3 := class_norm_real_mul_expRemainder_le (show 0 ≤ ρ ^ 2 / 4 by positivity) hx3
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
  have hsum : ‖((ρ / 2 : ℝ) : ℂ) * expRemainder (-u / 4) +
      ((ρ ^ 2 / 24 : ℝ) : ℂ) * expRemainder (-u / 2) +
        ((ρ ^ 2 / 4 : ℝ) : ℂ) * expRemainder (u / 2)‖ ≤
      ‖((ρ / 2 : ℝ) : ℂ) * expRemainder (-u / 4)‖ +
        ‖((ρ ^ 2 / 24 : ℝ) : ℂ) * expRemainder (-u / 2)‖ +
          ‖((ρ ^ 2 / 4 : ℝ) : ℂ) * expRemainder (u / 2)‖ := norm_add₃_le
  have e1 : ρ / 2 * (3 * (|u| / 4) ^ 3) = 3 / 128 * (|u| ^ 3 * ρ) := by ring
  have e2 : ρ ^ 2 / 24 * (3 * (|u| / 2) ^ 3) = 1 / 64 * (|u| ^ 3 * ρ ^ 2) := by ring
  have e3 : ρ ^ 2 / 4 * (3 * (|u| / 2) ^ 3) = 3 / 32 * (|u| ^ 3 * ρ ^ 2) := by ring
  have hU2 : 0 ≤ |u| ^ 3 * ρ ^ 2 := by positivity
  linarith

/-! ### Limits -/

theorem tendsto_classRadius_atTop : Tendsto (fun r : ℕ ↦ weightedRadius 1 r) atTop atTop := by
  have hb := (weightedQuadratic_pos 1).le
  have hc := (weightedQuartic_pos 1).le
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 / 2 + 2 * weightedQuadratic 1 + 4 * weightedQuartic 1 :=
    ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; linarith
  rw [tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (Nat.ceil (K * (|b| + 1) ^ 4 + K))] with r hr
  have hr' : K * (|b| + 1) ^ 4 + K ≤ (r : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hr)
  have hb4 : 0 ≤ K * (|b| + 1) ^ 4 := by positivity
  have hrK : K ≤ (r : ℝ) := by linarith
  have h1 : 1 ≤ weightedRadius 1 r :=
    (quarticRadius_pow_four_lower hb hc r (by rw [← hK]; exact hrK)).1
  have h4 : (r : ℝ) ≤ K * weightedRadius 1 r ^ 4 := by
    have := (quarticRadius_pow_four_lower hb hc r (by rw [← hK]; exact hrK)).2
    rw [← hK] at this
    exact this
  by_contra hlt
  have hlt' : weightedRadius 1 r < b := not_le.mp hlt
  have hρb : weightedRadius 1 r < |b| + 1 := lt_of_lt_of_le hlt' (by linarith [le_abs_self b])
  have h4' : weightedRadius 1 r ^ 4 < (|b| + 1) ^ 4 :=
    pow_lt_pow_left₀ hρb (by linarith) (by norm_num)
  have := mul_lt_mul_of_pos_left h4' hK0
  linarith

/-- `ρ_r² ≤ √(48 r)`. -/
theorem classRadius_sq_le_sqrt (r : ℕ) (hr : 0 < r) :
    weightedRadius 1 r ^ 2 ≤ Real.sqrt (48 * r) := by
  have hb := (weightedQuadratic_pos 1).le
  have hc := (weightedQuartic_pos 1).le
  have hρ : 0 < weightedRadius 1 r := quarticRadius_pos hb hc r hr
  have hm : quarticMean (weightedQuadratic 1) (weightedQuartic 1) (weightedRadius 1 r) = r :=
    quarticMean_quarticRadius hb hc r hr
  have hc' : weightedQuartic 1 = 1 / 192 := by unfold weightedQuartic; norm_num
  unfold quarticMean at hm
  rw [hc'] at hm
  apply Real.le_sqrt_of_sq_le
  have h1 : 0 ≤ weightedRadius 1 r / 2 := by positivity
  have h2 : 0 ≤ 2 * weightedQuadratic 1 * weightedRadius 1 r ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hb) (sq_nonneg _)
  have e : (weightedRadius 1 r ^ 2) ^ 2 = weightedRadius 1 r ^ 4 := by ring
  rw [e]
  linarith

private theorem class_tendsto_of_sq_tendsto_zero {f : ℕ → ℝ} (h0 : ∀ᶠ i in atTop, 0 ≤ f i)
    (h : Tendsto (fun i ↦ f i ^ 2) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have hs := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at hs
  apply hs.congr'
  filter_upwards [h0] with i hi
  simp [Function.comp, Real.sqrt_sq hi]

/-- The class characteristic function of `d₈ + e₈`, centered at `a` and scaled by `τ`, tends to
the characteristic function of a standard normal variable when `96τ² ∼ 7ρ²` and the center is
within a bounded distance of `r/4 + 5ρ²/48 - ρ/8`. -/
theorem classKernelRankCharFun_tendsto (s : ℝ) (r : ℕ → ℕ) (τ a : ℕ → ℝ)
    (hr : Tendsto r atTop atTop) (hτ0 : ∀ᶠ i in atTop, 0 < τ i)
    (hτ : Tendsto (fun i ↦ 7 * weightedRadius 1 (r i) ^ 2 / (96 * τ i ^ 2)) atTop (𝓝 1))
    (ha : ∃ K : ℝ, ∀ᶠ i in atTop,
      |(r i : ℝ) / 4 + 5 * weightedRadius 1 (r i) ^ 2 / 48 - weightedRadius 1 (r i) / 8 - a i| ≤
        K) :
    Tendsto (fun i ↦ Complex.exp (((-(s / τ i * a i) : ℝ) : ℂ) * Complex.I) *
      classKernelRankCharFun (r i) (s / τ i)) atTop
        (𝓝 (Complex.exp ((-(s ^ 2 / 2) : ℝ) : ℂ))) := by
  obtain ⟨C, hC, N, hN, hsad⟩ := classWeightedProfileSum_saddle_error
  obtain ⟨K, hK⟩ := ha
  have hb := (weightedQuadratic_pos 1).le
  have hc := (weightedQuartic_pos 1).le
  have hrN := hr.eventually_ge_atTop N
  have hr1 := hr.eventually_ge_atTop 1
  have hρ : Tendsto (fun i ↦ weightedRadius 1 (r i)) atTop atTop :=
    tendsto_classRadius_atTop.comp hr
  have hρ1 := hρ.eventually_ge_atTop 1
  have hρ2 : Tendsto (fun i ↦ weightedRadius 1 (r i) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp hρ
  -- `u² ρ² → 96 s²/7`
  have huρ : Tendsto (fun i ↦ (s / τ i) ^ 2 * weightedRadius 1 (r i) ^ 2) atTop
      (𝓝 (96 * s ^ 2 / 7)) := by
    have h := hτ.const_mul (96 * s ^ 2 / 7)
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [hτ0] with i hi
    field_simp <;> ring
  -- `u → 0`
  have hu2 : Tendsto (fun i ↦ (s / τ i) ^ 2) atTop (𝓝 0) := by
    have h := huρ.mul (tendsto_inv_atTop_zero.comp hρ2)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hρ1] with i hi
    have : weightedRadius 1 (r i) ≠ 0 := by linarith
    simp only [Function.comp]
    field_simp
  have habs : Tendsto (fun i ↦ |s / τ i|) atTop (𝓝 0) :=
    class_tendsto_of_sq_tendsto_zero (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by simpa only [sq_abs] using hu2)
  -- `u² ρ → 0`
  have huρ1 : Tendsto (fun i ↦ (s / τ i) ^ 2 * weightedRadius 1 (r i)) atTop (𝓝 0) := by
    have h := huρ.mul (tendsto_inv_atTop_zero.comp hρ)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hρ1] with i hi
    have : weightedRadius 1 (r i) ≠ 0 := by linarith
    simp only [Function.comp]
    field_simp
  -- `|u|³ ρ² → 0`
  have huρ3 : Tendsto (fun i ↦ |s / τ i| ^ 3 * weightedRadius 1 (r i) ^ 2) atTop (𝓝 0) := by
    have h := habs.mul huρ
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards with i
    rw [show |s / τ i| ^ 3 = |s / τ i| * (s / τ i) ^ 2 by rw [← sq_abs]; ring]
    ring
  -- `ρ²/r → 0`
  have hρr : Tendsto (fun i ↦ weightedRadius 1 (r i) ^ 2 / r i) atTop (𝓝 0) := by
    have hsq : Tendsto (fun i ↦ Real.sqrt 48 / Real.sqrt (r i)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop).comp hr))
    apply squeeze_zero' (Eventually.of_forall fun i ↦ by positivity) _ hsq
    filter_upwards [hr1] with i hi
    have hipos : (0 : ℝ) < r i := by exact_mod_cast hi
    have h := classRadius_sq_le_sqrt (r i) hi
    rw [Real.sqrt_mul (by norm_num)] at h
    rw [div_le_div_iff₀ hipos (Real.sqrt_pos.mpr hipos)]
    have hs := Real.mul_self_sqrt hipos.le
    calc weightedRadius 1 (r i) ^ 2 * Real.sqrt (r i)
        ≤ Real.sqrt 48 * Real.sqrt (r i) * Real.sqrt (r i) :=
          mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
      _ = Real.sqrt 48 * (r i) := by rw [mul_assoc, hs]
  -- `|u| ρ² / √r → 0`
  have hsadd : Tendsto (fun i ↦ |s / τ i| * weightedRadius 1 (r i) ^ 2 / Real.sqrt (r i)) atTop
      (𝓝 0) := by
    apply class_tendsto_of_sq_tendsto_zero (Eventually.of_forall fun i ↦ by positivity)
    have h := huρ.mul hρr
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hr1] with i hi
    have hipos : (0 : ℝ) < r i := by exact_mod_cast hi
    have e1 : (|s / τ i| * weightedRadius 1 (r i) ^ 2 / Real.sqrt (r i)) ^ 2 =
        (s / τ i) ^ 2 * weightedRadius 1 (r i) ^ 4 / (r i) := by
      rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt hipos.le]
      ring
    rw [e1]
    ring
  -- The centered exponent.
  set E : ℕ → ℂ := fun i ↦ (((s / τ i) * ((r i : ℝ) / 4 + 5 * weightedRadius 1 (r i) ^ 2 / 48 -
      weightedRadius 1 (r i) / 8 - a i) : ℝ) : ℂ) * Complex.I -
    ((7 * ((s / τ i) ^ 2 * weightedRadius 1 (r i) ^ 2) / 192 : ℝ) : ℂ) -
    (((s / τ i) ^ 2 * weightedRadius 1 (r i) / 64 : ℝ) : ℂ) +
    (classCharPerturbation (s / τ i) (weightedRadius 1 (r i)) -
      classCharMain (s / τ i) (weightedRadius 1 (r i)))
    with hE
  have hcenter : Tendsto (fun i ↦ (s / τ i) * ((r i : ℝ) / 4 +
      5 * weightedRadius 1 (r i) ^ 2 / 48 - weightedRadius 1 (r i) / 8 - a i)) atTop (𝓝 0) := by
    have hb : Tendsto (fun i ↦ |s / τ i| * K) atTop (𝓝 0) := by
      simpa using habs.mul_const K
    apply squeeze_zero_norm' _ hb
    filter_upwards [hK] with i hi
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
  have hrem : Tendsto (fun i ↦ classCharPerturbation (s / τ i) (weightedRadius 1 (r i)) -
      classCharMain (s / τ i) (weightedRadius 1 (r i))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ huρ3
    filter_upwards [hρ1, (tendsto_order.mp habs).2 1 one_pos] with i hi hui
    exact norm_classCharPerturbation_sub_main_le _ _ hui.le hi
  have hEt : Tendsto E atTop (𝓝 ((-(s ^ 2 / 2) : ℝ) : ℂ)) := by
    have h1 := (hcenter.ofReal).mul_const Complex.I
    have h2 := ((huρ.const_mul 7).div_const 192).ofReal
    have h3 := (huρ1.div_const 64).ofReal
    have h := ((h1.sub h2).sub h3).add hrem
    have hlim : ((0 : ℝ) : ℂ) * Complex.I - ((7 * (96 * s ^ 2 / 7) / 192 : ℝ) : ℂ) -
        ((0 / 64 : ℝ) : ℂ) + 0 = ((-(s ^ 2 / 2) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hlim] at h
    apply h.congr'
    filter_upwards with i
    simp only [hE]
  -- The decomposition.
  set err : ℕ → ℂ := fun i ↦
    classWeightedProfileSum (r i) (charWeight (-(s / τ i) / 4)) (charWeight (-(s / τ i) / 2))
      (charWeight (s / τ i / 2)) / (classCoefficient (r i) : ℂ) -
      Complex.exp (classCharPerturbation (s / τ i) (weightedRadius 1 (r i))) with herr
  have hdecomp : ∀ i, Complex.exp (((-(s / τ i * a i) : ℝ) : ℂ) * Complex.I) *
      classKernelRankCharFun (r i) (s / τ i) = Complex.exp (E i) +
        Complex.exp (((-(s / τ i * a i) + s / τ i * r i / 4 : ℝ) : ℂ) * Complex.I) * err i := by
    intro i
    rw [classKernelRankCharFun_eq]
    have hW : classWeightedProfileSum (r i) (charWeight (-(s / τ i) / 4))
        (charWeight (-(s / τ i) / 2)) (charWeight (s / τ i / 2)) / (classCoefficient (r i) : ℂ) =
        Complex.exp (classCharPerturbation (s / τ i) (weightedRadius 1 (r i))) + err i := by
      simp only [herr]
      ring
    rw [hW]
    have hexp : E i = ((-(s / τ i * a i) + s / τ i * r i / 4 : ℝ) : ℂ) * Complex.I +
        classCharPerturbation (s / τ i) (weightedRadius 1 (r i)) := by
      simp only [hE, classCharMain]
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
    have hexpb : Tendsto (fun i ↦ Real.exp ((|s / τ i| / 2) ^ 2 * weightedRadius 1 (r i) ^ 2))
        atTop (𝓝 (Real.exp (96 * s ^ 2 / 7 / 4))) := by
      apply (Real.continuous_exp.tendsto _).comp
      have h := huρ.div_const 4
      apply h.congr'
      filter_upwards with i
      rw [div_pow |s / τ i|, sq_abs]
      ring
    have hb' := (hexpb.mul hsadd).const_mul (C / 2)
    rw [mul_zero, mul_zero] at hb'
    apply squeeze_zero_norm' _ hb'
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
    have hone := norm_exp_classCharPerturbation_le_one (s / τ i) (weightedRadius 1 (r i))
      (quarticRadius_pos hb hc (r i) (lt_of_lt_of_le hN hi)).le
    change ‖err i‖ ≤ _
    simp only [herr]
    refine hs.trans ?_
    have hX : 0 ≤ Real.exp ((|s / τ i| / 2) ^ 2 * weightedRadius 1 (r i) ^ 2) * (|s / τ i| / 2) *
        weightedRadius 1 (r i) ^ 2 / Real.sqrt (r i) := by positivity
    have hP : classWeightPerturbation (charWeight (-(s / τ i) / 4))
        (charWeight (-(s / τ i) / 2)) (charWeight (s / τ i / 2)) (weightedRadius 1 (r i)) =
        classCharPerturbation (s / τ i) (weightedRadius 1 (r i)) := rfl
    rw [hP]
    calc C * ‖Complex.exp (classCharPerturbation (s / τ i) (weightedRadius 1 (r i)))‖ *
          Real.exp ((|s / τ i| / 2) ^ 2 * weightedRadius 1 (r i) ^ 2) * (|s / τ i| / 2) *
            weightedRadius 1 (r i) ^ 2 / Real.sqrt (r i)
        = C * ‖Complex.exp (classCharPerturbation (s / τ i) (weightedRadius 1 (r i)))‖ *
            (Real.exp ((|s / τ i| / 2) ^ 2 * weightedRadius 1 (r i) ^ 2) * (|s / τ i| / 2) *
              weightedRadius 1 (r i) ^ 2 / Real.sqrt (r i)) := by ring
      _ ≤ C * 1 * (Real.exp ((|s / τ i| / 2) ^ 2 * weightedRadius 1 (r i) ^ 2) *
            (|s / τ i| / 2) * weightedRadius 1 (r i) ^ 2 / Real.sqrt (r i)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hone hC.le) hX
      _ = C / 2 * (Real.exp ((|s / τ i| / 2) ^ 2 * weightedRadius 1 (r i) ^ 2) *
            (|s / τ i| * weightedRadius 1 (r i) ^ 2 / Real.sqrt (r i))) := by ring
  have hmain := ((Complex.continuous_exp.tendsto _).comp hEt).add herrt
  rw [add_zero] at hmain
  exact hmain.congr' (Eventually.of_forall fun i ↦ (hdecomp i).symm)

end SymmetricSubgroupAsymptotics
