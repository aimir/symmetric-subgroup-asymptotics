module

public import SymmetricSubgroupAsymptotics.Counting.KernelRankLimitLaw
public import SymmetricSubgroupAsymptotics.GroupTheory.OrderStatistics
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-!
# The limit law of `log₂ |H|`

Let `H` be a uniform random subgroup of `S_n`, and let `orderLogLaw n` be the distribution of
`(log₂ |H| - E[log₂ |H|]) / (n/12)^{1/4}`. If T1 holds, then `orderLogLaw n` converges weakly to
the standard normal distribution (`tendsto_orderLogLaw_of_T1`). `orderLogLimitLaw_of_T1` states
this with the definitions unfolded.

By Lévy's continuity theorem it suffices that the characteristic functions converge. By the
transfer theorems of `OrderTransfer`, applied to the real and imaginary parts, the characteristic
function is that of the model up to `O(2^{-cn})`. In the model, the order is `2^{t + dim W}` for
even `n`, where `t = d₈ + e₈`. The characteristic function factors into that of `t`, which is
asymptotically normal by `kernelRankCharFun_tendsto`, and that of `dim W`, whose variance is
bounded. For odd `n` the model is a mixture, and its part of rank `R` has weight
`O(n^{-1/4})`.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology ENNReal Classical
open Filter MeasureTheory ProbabilityTheory

namespace SymmetricSubgroupAsymptotics

/-! ### The kernel rank with bounded errors -/

/-- `kernelRankCharFun_tendsto` with `24τ² = ρ² + O(1)`. -/
theorem kernelRankCharFun_tendsto_of_bounded (s : ℝ) (r : ℕ → ℕ) (τ a : ℕ → ℝ)
    (hr : Tendsto r atTop atTop) (hτ0 : ∀ᶠ i in atTop, 0 < τ i)
    (hτ : ∃ K : ℝ, ∀ᶠ i in atTop, |saddleRadius (r i) ^ 2 - 24 * τ i ^ 2| ≤ K)
    (ha : ∃ K : ℝ, ∀ᶠ i in atTop,
      |(r i : ℝ) / 4 + saddleRadius (r i) ^ 2 / 24 - saddleRadius (r i) / 8 - a i| ≤ K) :
    Tendsto (fun i ↦ Complex.exp (((-(s / τ i * a i) : ℝ) : ℂ) * Complex.I) *
      kernelRankCharFun (r i) (s / τ i)) atTop (𝓝 (Complex.exp ((-(s ^ 2 / 2) : ℝ) : ℂ))) := by
  refine kernelRankCharFun_tendsto s r τ a hr hτ0 ?_ ha
  obtain ⟨K, hK⟩ := hτ
  have hρ2 : Tendsto (fun i ↦ saddleRadius (r i) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_saddleRadius_atTop.comp hr)
  have hT : Tendsto (fun i ↦ 24 * τ i ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-K) hρ2)
    filter_upwards [hK] with i hi
    linarith [(abs_le.mp hi).2]
  have hz : Tendsto (fun i ↦ (saddleRadius (r i) ^ 2 - 24 * τ i ^ 2) / (24 * τ i ^ 2)) atTop
      (𝓝 0) := by
    have hb : Tendsto (fun i ↦ |K| / (24 * τ i ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hT
    apply squeeze_zero_norm' _ hb
    filter_upwards [hK, hτ0] with i hi hτi
    have hpos : 0 < 24 * τ i ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (hi.trans (le_abs_self K)) hpos.le
  have h := hz.const_add 1
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [hτ0] with i hτi
  have hpos : 0 < 24 * τ i ^ 2 := by positivity
  rw [sub_div, div_self hpos.ne']
  ring

/-! ### The dimension of a uniform subspace -/

/-- The characteristic function of `dim W - R/2` for a uniform subspace `W` of `F_2^R`. -/
def dimensionCharFun (R : ℕ) (u : ℝ) : ℂ :=
  (∑ j ∈ Finset.range (R + 1), (binaryGaussianCoefficient R j : ℂ) *
    Complex.exp (((u * ((j : ℝ) - R / 2) : ℝ) : ℂ) * Complex.I)) / (binarySubspaceCount R : ℂ)

theorem norm_dimensionCharFun_le_one (R : ℕ) (u : ℝ) : ‖dimensionCharFun R u‖ ≤ 1 := by
  have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
  unfold dimensionCharFun
  rw [norm_div, Complex.norm_natCast, div_le_one hG, ← gaussianCoefficient_sum_real]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j hj ↦ ?_))
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_ratCast,
    abs_of_nonneg (gaussianCoefficient_nonneg_real hj)]

theorem norm_dimensionCharFun_sub_one_le (R : ℕ) (u : ℝ) :
    ‖dimensionCharFun R u - 1‖ ≤ |u| * (1 + dimensionVariance R) := by
  have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
  have hsum := gaussianCoefficient_sum_real R
  have hGc : (binarySubspaceCount R : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
  have hsumc : ∑ j ∈ Finset.range (R + 1), (binaryGaussianCoefficient R j : ℂ) =
      (binarySubspaceCount R : ℂ) := by exact_mod_cast hsum
  have hdiff : dimensionCharFun R u - 1 = (∑ j ∈ Finset.range (R + 1),
      (binaryGaussianCoefficient R j : ℂ) *
        (Complex.exp (((u * ((j : ℝ) - R / 2) : ℝ) : ℂ) * Complex.I) - 1)) /
      (binarySubspaceCount R : ℂ) := by
    unfold dimensionCharFun
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsumc]
    rw [sub_div, div_self hGc]
  have hV : dimensionVariance R * binarySubspaceCount R = ∑ j ∈ Finset.range (R + 1),
      (binaryGaussianCoefficient R j : ℝ) * ((j : ℝ) - R / 2) ^ 2 := by
    unfold dimensionVariance
    rw [div_mul_cancel₀ _ hG.ne']
  rw [hdiff, norm_div, Complex.norm_natCast, div_le_iff₀ hG]
  calc ‖∑ j ∈ Finset.range (R + 1), (binaryGaussianCoefficient R j : ℂ) *
        (Complex.exp (((u * ((j : ℝ) - R / 2) : ℝ) : ℂ) * Complex.I) - 1)‖
      ≤ ∑ j ∈ Finset.range (R + 1), (binaryGaussianCoefficient R j : ℝ) *
          (|u| * (1 + ((j : ℝ) - R / 2) ^ 2)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        rw [norm_mul, Complex.norm_ratCast, abs_of_nonneg (gaussianCoefficient_nonneg_real hj)]
        apply mul_le_mul_of_nonneg_left _ (gaussianCoefficient_nonneg_real hj)
        refine (norm_exp_I_sub_one_le _).trans ?_
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg u)
        nlinarith [abs_nonneg ((j : ℝ) - R / 2), sq_abs ((j : ℝ) - R / 2),
          sq_nonneg (|(j : ℝ) - R / 2| - 1)]
    _ = |u| * (∑ j ∈ Finset.range (R + 1), (binaryGaussianCoefficient R j : ℝ) +
          ∑ j ∈ Finset.range (R + 1), (binaryGaussianCoefficient R j : ℝ) *
            ((j : ℝ) - R / 2) ^ 2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = |u| * (1 + dimensionVariance R) * binarySubspaceCount R := by
        rw [hsum, ← hV]
        ring

theorem dimensionCharFun_tendsto_one {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (R : ℕ → ℕ) :
    Tendsto (fun i ↦ dimensionCharFun (R i) (u i)) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := dimensionVariance_le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun i ↦ |u i| * (1 + C)) atTop (𝓝 0) := by
    have h := ((tendsto_zero_iff_abs_tendsto_zero _).mp hu).mul_const (1 + C)
    rw [zero_mul] at h
    exact h
  apply squeeze_zero (fun i ↦ norm_nonneg _) _ hb
  intro i
  refine (norm_dimensionCharFun_sub_one_le _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith [hC (R i)]) (abs_nonneg _)

theorem norm_kernelRankCharFun_le_one (r : ℕ) (u : ℝ) : ‖kernelRankCharFun r u‖ ≤ 1 := by
  have hc : (0 : ℝ) < criticalCoefficient r := by exact_mod_cast criticalCoefficient_pos r
  unfold kernelRankCharFun
  rw [norm_div, Complex.norm_ratCast, abs_of_pos hc, div_le_one hc, ← profileWeight_sum_real]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ ↦ ?_))
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_ratCast,
    abs_of_nonneg (by exact_mod_cast p.weight_pos.le)]

theorem norm_charProduct_le_one (r R : ℕ) (x u : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) * kernelRankCharFun r u * dimensionCharFun R u‖ ≤ 1 := by
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact mul_le_one₀ (norm_kernelRankCharFun_le_one r u) (norm_nonneg _)
    (norm_dimensionCharFun_le_one R u)

/-! ### The model with complex test functions -/

/-- The point `e^{it(log₂ M - m)/τ}` of the unit circle. -/
def orderCharWeight (t m τ : ℝ) (M : ℕ) : ℂ :=
  Complex.exp (((t * ((Real.logb 2 M - m) / τ) : ℝ) : ℂ) * Complex.I)

theorem norm_orderCharWeight (t m τ : ℝ) (M : ℕ) : ‖orderCharWeight t m τ M‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- `evenOrderModelMean` for complex functions. -/
def evenOrderModelMeanC (R : ℕ) (g : ℕ → ℂ) : ℂ :=
  (∑ p ∈ criticalProfiles R, ((p.weight : ℝ) : ℂ) * ∑ j ∈ Finset.range (R + 1),
      ((binaryGaussianCoefficient R j : ℝ) : ℂ) * g (2 ^ (p.kernelRank + j))) /
    (((criticalCoefficient R : ℝ) * binarySubspaceCount R : ℝ) : ℂ)

/-- `oddOrderModelMean` for complex functions. -/
def oddOrderModelMeanC (R : ℕ) (g : ℕ → ℂ) : ℂ :=
  (∑ p ∈ criticalProfiles R, ((p.weight : ℝ) : ℂ) * ∑ j ∈ Finset.range (R + 1),
      ((binaryGaussianCoefficient R j : ℝ) : ℂ) * g (2 ^ (p.kernelRank + j)) +
    (∑ p ∈ criticalProfiles (R - 1), ((p.weight : ℝ) : ℂ) * ∑ j ∈ Finset.range (R + 1),
      ((binaryGaussianCoefficient R j : ℝ) : ℂ) * g (3 * 2 ^ (p.kernelRank + j))) /
        ((6 : ℝ) : ℂ)) /
    ((((criticalCoefficient R : ℝ) + criticalCoefficient (R - 1) / 6) *
      binarySubspaceCount R : ℝ) : ℂ)

theorem evenOrderModelMeanC_re (R : ℕ) (g : ℕ → ℂ) :
    (evenOrderModelMeanC R g).re = evenOrderModelMean R (fun M ↦ (g M).re) := by
  unfold evenOrderModelMeanC evenOrderModelMean
  simp only [Complex.div_ofReal_re, Complex.re_sum, Complex.re_ofReal_mul]

theorem evenOrderModelMeanC_im (R : ℕ) (g : ℕ → ℂ) :
    (evenOrderModelMeanC R g).im = evenOrderModelMean R (fun M ↦ (g M).im) := by
  unfold evenOrderModelMeanC evenOrderModelMean
  simp only [Complex.div_ofReal_im, Complex.im_sum, Complex.im_ofReal_mul]

theorem oddOrderModelMeanC_re (R : ℕ) (g : ℕ → ℂ) :
    (oddOrderModelMeanC R g).re = oddOrderModelMean R (fun M ↦ (g M).re) := by
  unfold oddOrderModelMeanC oddOrderModelMean
  simp only [Complex.div_ofReal_re, Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul]

theorem oddOrderModelMeanC_im (R : ℕ) (g : ℕ → ℂ) :
    (oddOrderModelMeanC R g).im = oddOrderModelMean R (fun M ↦ (g M).im) := by
  unfold oddOrderModelMeanC oddOrderModelMean
  simp only [Complex.div_ofReal_im, Complex.add_im, Complex.im_sum, Complex.im_ofReal_mul]

theorem finsum_div_natCast_re {α : Type*} [Finite α] (f : α → ℂ) (s : ℕ) :
    ((∑ᶠ a, f a) / (s : ℂ)).re = (∑ᶠ a, (f a).re) / s := by
  have := Fintype.ofFinite α
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Complex.re_sum]

theorem finsum_div_natCast_im {α : Type*} [Finite α] (f : α → ℂ) (s : ℕ) :
    ((∑ᶠ a, f a) / (s : ℂ)).im = (∑ᶠ a, (f a).im) / s := by
  have := Fintype.ofFinite α
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_im, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Complex.im_sum]

/-- `even_orderMean_transfer_of_T1` for complex functions bounded by `1`. -/
theorem even_orderMeanC_transfer_of_T1 (hT1 : T1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R → ∀ g : ℕ → ℂ, (∀ M, ‖g M‖ ≤ 1) →
      ‖(∑ᶠ H : Subgroup (Equiv.Perm (Fin (2 * R))), g (Nat.card H)) /
            (subgroupCount (2 * R) : ℂ) - evenOrderModelMeanC R g‖ ≤
        2 * K * (2 : ℝ) ^ (-c * R) := by
  obtain ⟨c, K, hc, hK, N, htr⟩ := even_orderMean_transfer_of_T1 hT1
  refine ⟨c, K, hc, hK, N, fun R hR g hg ↦ ?_⟩
  have h1 := htr R hR (fun M ↦ (g M).re) 1
    (fun M _ _ ↦ (Complex.abs_re_le_norm _).trans (hg M))
  have h2 := htr R hR (fun M ↦ (g M).im) 1
    (fun M _ _ ↦ (Complex.abs_im_le_norm _).trans (hg M))
  beta_reduce at h1 h2
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, finsum_div_natCast_re, finsum_div_natCast_im,
    evenOrderModelMeanC_re, evenOrderModelMeanC_im]
  linarith

/-- `odd_orderMean_transfer_of_T1` for complex functions bounded by `1`. -/
theorem odd_orderMeanC_transfer_of_T1 (hT1 : T1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R → ∀ g : ℕ → ℂ, (∀ M, ‖g M‖ ≤ 1) →
      ‖(∑ᶠ H : Subgroup (Equiv.Perm (Fin (2 * R + 1))), g (Nat.card H)) /
            (subgroupCount (2 * R + 1) : ℂ) - oddOrderModelMeanC R g‖ ≤
        2 * K * (2 : ℝ) ^ (-c * R) := by
  obtain ⟨c, K, hc, hK, N, htr⟩ := odd_orderMean_transfer_of_T1 hT1
  refine ⟨c, K, hc, hK, N, fun R hR g hg ↦ ?_⟩
  have h1 := htr R hR (fun M ↦ (g M).re) 1
    (fun M _ _ ↦ (Complex.abs_re_le_norm _).trans (hg M))
  have h2 := htr R hR (fun M ↦ (g M).im) 1
    (fun M _ _ ↦ (Complex.abs_im_le_norm _).trans (hg M))
  beta_reduce at h1 h2
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, finsum_div_natCast_re, finsum_div_natCast_im,
    oddOrderModelMeanC_re, oddOrderModelMeanC_im]
  linarith

/-! ### Factorization of the model -/

private theorem sum_sum_factor {ι κ : Type*} (s : Finset ι) (t : Finset κ) (w : ι → ℂ)
    (c : κ → ℂ) (E : ℂ) (f : ι → ℂ) (h : κ → ℂ) :
    ∑ p ∈ s, w p * ∑ j ∈ t, c j * (E * f p * h j) =
      E * (∑ p ∈ s, w p * f p) * ∑ j ∈ t, c j * h j := by
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- A model sum factors into the characteristic functions of `t` and of `dim W`. -/
theorem modelSum_eq (r R : ℕ) (f : ℕ → ℕ) (ℓ t m τ : ℝ)
    (hf : ∀ k, Real.logb 2 (f k : ℝ) = ℓ + k) :
    ∑ p ∈ criticalProfiles r, ((p.weight : ℝ) : ℂ) * ∑ j ∈ Finset.range (R + 1),
      ((binaryGaussianCoefficient R j : ℝ) : ℂ) * orderCharWeight t m τ (f (p.kernelRank + j)) =
    ((criticalCoefficient r : ℝ) : ℂ) * ((binarySubspaceCount R : ℝ) : ℂ) *
      (Complex.exp (((-(t / τ * (m - ℓ - R / 2)) : ℝ) : ℂ) * Complex.I) *
        kernelRankCharFun r (t / τ) * dimensionCharFun R (t / τ)) := by
  have hterm : ∀ (p : CriticalProfile) (j : ℕ), orderCharWeight t m τ (f (p.kernelRank + j)) =
      Complex.exp (((-(t / τ * (m - ℓ - R / 2)) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((t / τ * p.kernelRank : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((t / τ * ((j : ℝ) - R / 2) : ℝ) : ℂ) * Complex.I) := by
    intro p j
    unfold orderCharWeight
    rw [hf, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [hterm]
  rw [sum_sum_factor]
  unfold kernelRankCharFun dimensionCharFun
  have hC : (criticalCoefficient r : ℂ) ≠ 0 := by exact_mod_cast (criticalCoefficient_pos r).ne'
  have hG : (binarySubspaceCount R : ℂ) ≠ 0 := by
    exact_mod_cast (binarySubspaceCount_pos R).ne'
  simp only [Complex.ofReal_ratCast, Complex.ofReal_natCast]
  field_simp

theorem evenModelSum_eq (r R : ℕ) (t m τ : ℝ) :
    ∑ p ∈ criticalProfiles r, ((p.weight : ℝ) : ℂ) * ∑ j ∈ Finset.range (R + 1),
      ((binaryGaussianCoefficient R j : ℝ) : ℂ) * orderCharWeight t m τ (2 ^ (p.kernelRank + j)) =
    ((criticalCoefficient r : ℝ) : ℂ) * ((binarySubspaceCount R : ℝ) : ℂ) *
      (Complex.exp (((-(t / τ * (m - 0 - R / 2)) : ℝ) : ℂ) * Complex.I) *
        kernelRankCharFun r (t / τ) * dimensionCharFun R (t / τ)) :=
  modelSum_eq r R (fun k ↦ 2 ^ k) 0 t m τ fun k ↦ by
    show Real.logb 2 ((2 ^ k : ℕ) : ℝ) = 0 + k
    rw [logb_two_pow_cast, zero_add]

theorem oddModelSum_eq (r R : ℕ) (t m τ : ℝ) :
    ∑ p ∈ criticalProfiles r, ((p.weight : ℝ) : ℂ) * ∑ j ∈ Finset.range (R + 1),
      ((binaryGaussianCoefficient R j : ℝ) : ℂ) *
        orderCharWeight t m τ (3 * 2 ^ (p.kernelRank + j)) =
    ((criticalCoefficient r : ℝ) : ℂ) * ((binarySubspaceCount R : ℝ) : ℂ) *
      (Complex.exp (((-(t / τ * (m - Real.logb 2 3 - R / 2)) : ℝ) : ℂ) * Complex.I) *
        kernelRankCharFun r (t / τ) * dimensionCharFun R (t / τ)) :=
  modelSum_eq r R (fun k ↦ 3 * 2 ^ k) (Real.logb 2 3) t m τ fun k ↦ by
    show Real.logb 2 ((3 * 2 ^ k : ℕ) : ℝ) = Real.logb 2 3 + k
    exact logb_three_mul_two_pow_cast k

theorem evenOrderModelMeanC_orderCharWeight (R : ℕ) (t m τ : ℝ) :
    evenOrderModelMeanC R (orderCharWeight t m τ) =
      Complex.exp (((-(t / τ * (m - 0 - R / 2)) : ℝ) : ℂ) * Complex.I) *
        kernelRankCharFun R (t / τ) * dimensionCharFun R (t / τ) := by
  unfold evenOrderModelMeanC
  rw [evenModelSum_eq]
  have hC : ((criticalCoefficient R : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (criticalCoefficient_pos R).ne'
  have hG : ((binarySubspaceCount R : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (binarySubspaceCount_pos R).ne'
  rw [Complex.ofReal_mul, mul_div_cancel_left₀ _ (mul_ne_zero hC hG)]

private theorem mixture_eq (a b G : ℝ) (ha : 0 < a) (hb : 0 < b) (hG : 0 < G) (X Y : ℂ) :
    ((a : ℂ) * (G : ℂ) * X + (b : ℂ) * (G : ℂ) * Y / ((6 : ℝ) : ℂ)) /
        (((a + b / 6) * G : ℝ) : ℂ) - Y =
      ((a / (a + b / 6) : ℝ) : ℂ) * (X - Y) := by
  have h1 : ((a + b / 6 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hG' : (G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG.ne'
  have h6 : ((a * 6 + b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  push_cast at h1 h6 ⊢
  field_simp
  ring

/-- The odd model is the model of rank `R - 1`, with an orbit of length `3`, up to a term of
weight `c_R / (c_R + c_{R-1}/6)`. -/
theorem oddOrderModelMeanC_orderCharWeight (R : ℕ) (t m τ : ℝ) :
    oddOrderModelMeanC R (orderCharWeight t m τ) -
        Complex.exp (((-(t / τ * (m - Real.logb 2 3 - R / 2)) : ℝ) : ℂ) * Complex.I) *
          kernelRankCharFun (R - 1) (t / τ) * dimensionCharFun R (t / τ) =
      (((criticalCoefficient R : ℝ) /
          ((criticalCoefficient R : ℝ) + criticalCoefficient (R - 1) / 6) : ℝ) : ℂ) *
        (Complex.exp (((-(t / τ * (m - 0 - R / 2)) : ℝ) : ℂ) * Complex.I) *
            kernelRankCharFun R (t / τ) * dimensionCharFun R (t / τ) -
          Complex.exp (((-(t / τ * (m - Real.logb 2 3 - R / 2)) : ℝ) : ℂ) * Complex.I) *
            kernelRankCharFun (R - 1) (t / τ) * dimensionCharFun R (t / τ)) := by
  unfold oddOrderModelMeanC
  rw [evenModelSum_eq, oddModelSum_eq]
  exact mixture_eq _ _ _ (by exact_mod_cast criticalCoefficient_pos R)
    (by exact_mod_cast criticalCoefficient_pos (R - 1))
    (by exact_mod_cast binarySubspaceCount_pos R) _ _

/-! ### The law of `log₂ |H|` -/

/-- The mean of `log₂ |H|` over the subgroups `H` of `S_n`. -/
def orderLogMean (n : ℕ) : ℝ :=
  (∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), Real.logb 2 (Nat.card H)) / subgroupCount n

/-- The scale `(n/12)^{1/4}`, the asymptotic standard deviation of `log₂ |H|`. -/
def orderLogScale (n : ℕ) : ℝ := ((n : ℝ) / 12) ^ (1 / 4 : ℝ)

/-- The distribution of `(log₂ |H| - E[log₂ |H|]) / (n/12)^{1/4}` for a uniform random subgroup
`H` of `S_n`. -/
def orderLogLaw (n : ℕ) : Measure ℝ :=
  (subgroupCount n : ℝ≥0∞)⁻¹ • Measure.sum (fun H : Subgroup (Equiv.Perm (Fin n)) ↦
    Measure.dirac ((Real.logb 2 (Nat.card H) - orderLogMean n) / orderLogScale n))

theorem isProbabilityMeasure_empirical {α : Type*} [Finite α] [Nonempty α] (Z : α → ℝ) :
    IsProbabilityMeasure ((Nat.card α : ℝ≥0∞)⁻¹ • Measure.sum (fun a ↦ Measure.dirac (Z a))) := by
  have := Fintype.ofFinite α
  constructor
  rw [Measure.smul_apply, Measure.sum_fintype, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  rw [Fintype.card_eq_nat_card]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Nat.card_pos.ne') (ENNReal.natCast_ne_top _)

theorem charFun_empirical {α : Type*} [Finite α] (Z : α → ℝ) (t : ℝ) :
    charFun ((Nat.card α : ℝ≥0∞)⁻¹ • Measure.sum (fun a ↦ Measure.dirac (Z a))) t =
      (∑ᶠ a, Complex.exp (((t * Z a : ℝ) : ℂ) * Complex.I)) / (Nat.card α : ℂ) := by
  have := Fintype.ofFinite α
  rw [charFun_apply_real, Measure.sum_fintype, integral_smul_measure,
    integral_finsetSum_measure (fun a _ ↦ integrable_dirac enorm_lt_top),
    finsum_eq_sum_of_fintype]
  simp only [integral_dirac]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
  push_cast
  rw [div_eq_inv_mul]

instance orderLogLaw.isProbabilityMeasure (n : ℕ) : IsProbabilityMeasure (orderLogLaw n) := by
  unfold orderLogLaw subgroupCount
  exact isProbabilityMeasure_empirical _

theorem orderLogLaw_charFun (n : ℕ) (t : ℝ) :
    charFun (orderLogLaw n) t =
      (∑ᶠ H : Subgroup (Equiv.Perm (Fin n)),
          orderCharWeight t (orderLogMean n) (orderLogScale n) (Nat.card H)) /
        (subgroupCount n : ℂ) := by
  unfold orderLogLaw subgroupCount
  exact charFun_empirical _ t

theorem charFun_gaussianReal_zero_one (t : ℝ) :
    charFun (gaussianReal 0 1) t = Complex.exp ((-(t ^ 2 / 2) : ℝ) : ℂ) := by
  rw [charFun_gaussianReal]
  congr 1
  push_cast
  ring

/-! ### Scales -/

theorem saddleRadius_scale_bounds (r : ℕ) (hr : 0 < r) :
    |saddleRadius r ^ 2 - saddleScale r ^ 2| ≤ 320 ∧ |saddleRadius r - saddleScale r| ≤ 320 := by
  have h := rho_sq_error r hr
  have hξ1 := one_le_saddleScale r hr
  have hρ := saddleRadius_pos r hr
  have hle := saddleRadius_le_scale r hr
  have h304 : 304 / saddleScale r ≤ 304 := div_le_self (by norm_num) hξ1
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have hsq : saddleScale r ^ 2 - saddleRadius r ^ 2 ≤ 320 := by linarith
  have hsq0 : 0 ≤ saddleScale r ^ 2 - saddleRadius r ^ 2 := by nlinarith
  have hlin : saddleScale r - saddleRadius r ≤ 320 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (by linarith : (0 : ℝ) ≤ saddleScale r +
      saddleRadius r - 1)]
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith

theorem twentyfour_mul_orderLogScale_sq (n : ℕ) :
    24 * orderLogScale n ^ 2 = ((48 * (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 := by
  unfold orderLogScale
  have hx : (0 : ℝ) ≤ (n : ℝ) / 12 := by positivity
  have h4 := rpow_quarter_pow_four hx
  have h4' : ((((n : ℝ) / 12) ^ (1 / 4 : ℝ)) ^ 2) ^ 2 = (n : ℝ) / 12 := by
    calc ((((n : ℝ) / 12) ^ (1 / 4 : ℝ)) ^ 2) ^ 2 = (((n : ℝ) / 12) ^ (1 / 4 : ℝ)) ^ 4 := by
          ring
      _ = _ := h4
  have hsq : (((n : ℝ) / 12) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt ((n : ℝ) / 12) := by
    conv_rhs => rw [← h4']
    rw [Real.sqrt_sq (by positivity)]
  rw [hsq, sqrt_div_twelve]
  ring

theorem eta_two_mul (R : ℕ) : (48 * ((2 * R : ℕ) : ℝ)) ^ (1 / 4 : ℝ) = saddleScale R := by
  unfold saddleScale
  congr 1
  push_cast
  ring

/-- For `n = 2R + 1`, `(48n)^{1/4}` is close to `ξ_{R-1}`. -/
theorem eta_odd_bounds (R : ℕ) (hR : 1 ≤ R) :
    |((48 * ((2 * R + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 - saddleScale (R - 1) ^ 2| ≤ 144 ∧
      |(48 * ((2 * R + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) - saddleScale (R - 1)| ≤ 144 := by
  have hη4 := eta_pow_four (2 * R + 1)
  have hξ4 := saddleScale_pow_four (R - 1)
  have hn1 : (1 : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * R + 1)
  have hη1 : 1 ≤ (48 * ((2 * R + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hd : ((48 * ((2 * R + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 - saddleScale (R - 1) ^ 4 = 144 := by
    rw [hη4, hξ4, Nat.cast_sub hR]
    push_cast
    ring
  have h1 := sq_sub_sq_le_of_pow_four (by linarith) (saddleScale_nonneg _) hd
  have h2 := sub_le_of_pow_four (by linarith) (saddleScale_nonneg _) hd
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 144)] at h1 h2
  have h3 : 144 / ((48 * ((2 * R + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 ≤ 144 :=
    div_le_self (by norm_num) (one_le_pow₀ hη1)
  have h4 : 144 / ((48 * ((2 * R + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) ^ 3 ≤ 144 :=
    div_le_self (by norm_num) (one_le_pow₀ hη1)
  exact ⟨h1.trans h3, h2.trans h4⟩

theorem orderLogScale_tendsto {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun i ↦ orderLogScale (n i)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp
    ((tendsto_natCast_atTop_atTop.comp hn).atTop_div_const (by norm_num))

theorem tendsto_two_rpow_neg {c : ℝ} (hc : 0 < c) :
    Tendsto (fun R : ℕ ↦ (2 : ℝ) ^ (-c * R)) atTop (𝓝 0) :=
  (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hc))

theorem tendsto_of_even_odd {α : Type*} [TopologicalSpace α] {f : ℕ → α} {x : α}
    (he : Tendsto (fun R ↦ f (2 * R)) atTop (𝓝 x))
    (ho : Tendsto (fun R ↦ f (2 * R + 1)) atTop (𝓝 x)) : Tendsto f atTop (𝓝 x) := by
  intro U hU
  have h1 := he hU
  have h2 := ho hU
  rw [Filter.mem_map, Filter.mem_atTop_sets] at h1 h2 ⊢
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨2 * N1 + 2 * N2 + 1, fun n hn ↦ ?_⟩
  obtain ⟨R, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact hN1 R (by omega)
  · exact hN2 R (by omega)

/-! ### Convergence of the characteristic functions -/

theorem orderLogCharFun_even_tendsto (hT1 : T1) (t : ℝ) :
    Tendsto (fun R ↦ charFun (orderLogLaw (2 * R)) t) atTop
      (𝓝 (Complex.exp ((-(t ^ 2 / 2) : ℝ) : ℂ))) := by
  obtain ⟨c, K, hc, hK, N, htr⟩ := even_orderMeanC_transfer_of_T1 hT1
  obtain ⟨C, hC, NM, hmean⟩ := orderLogMean_even_of_T1 hT1
  have h2R : Tendsto (fun R : ℕ ↦ 2 * R) atTop atTop :=
    tendsto_atTop_mono (fun R ↦ show R ≤ _ by omega) tendsto_id
  have hmain : Tendsto (fun R : ℕ ↦ Complex.exp (((-(t / orderLogScale (2 * R) *
      (orderLogMean (2 * R) - 0 - R / 2)) : ℝ) : ℂ) * Complex.I) *
        kernelRankCharFun R (t / orderLogScale (2 * R))) atTop
      (𝓝 (Complex.exp ((-(t ^ 2 / 2) : ℝ) : ℂ))) := by
    refine kernelRankCharFun_tendsto_of_bounded t (fun R ↦ R) (fun R ↦ orderLogScale (2 * R))
      (fun R ↦ orderLogMean (2 * R) - 0 - R / 2) tendsto_id ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with R hR
      show 0 < orderLogScale (2 * R)
      unfold orderLogScale
      exact Real.rpow_pos_of_pos
        (div_pos (by exact_mod_cast (by omega : 0 < 2 * R)) (by norm_num)) _
    · refine ⟨320, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with R hR
      show |saddleRadius R ^ 2 - 24 * orderLogScale (2 * R) ^ 2| ≤ 320
      rw [twentyfour_mul_orderLogScale_sq, eta_two_mul]
      exact (saddleRadius_scale_bounds R hR).1
    · refine ⟨C + 60, ?_⟩
      filter_upwards [eventually_ge_atTop (NM + 1)] with R hR
      show |(R : ℝ) / 4 + saddleRadius R ^ 2 / 24 - saddleRadius R / 8 -
        (orderLogMean (2 * R) - 0 - R / 2)| ≤ C + 60
      have hm := hmean (2 * R) (by omega) (even_two_mul R)
      have hq := rpow_neg_quarter_le_one (by omega : 0 < 2 * R)
      rw [sqrt_div_twelve, eta_two_mul] at hm
      obtain ⟨b1, b2⟩ := saddleRadius_scale_bounds R (by omega)
      have hcast : ((2 * R : ℕ) : ℝ) = 2 * R := by push_cast; ring
      have hCq : C * ((2 * R : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤ C := mul_le_of_le_one_right hC.le hq
      obtain ⟨m1, m2⟩ := abs_le.mp (hm.trans hCq)
      obtain ⟨c1, c2⟩ := abs_le.mp b1
      obtain ⟨d1, d2⟩ := abs_le.mp b2
      unfold orderLogMean
      rw [abs_le]
      constructor <;> linarith
  have hu : Tendsto (fun R ↦ t / orderLogScale (2 * R)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (orderLogScale_tendsto h2R)
  have hD : Tendsto (fun R ↦ dimensionCharFun R (t / orderLogScale (2 * R))) atTop (𝓝 1) :=
    dimensionCharFun_tendsto_one hu _
  have hmodel := hmain.mul hD
  rw [mul_one] at hmodel
  have herr : Tendsto (fun R ↦ charFun (orderLogLaw (2 * R)) t -
      evenOrderModelMeanC R (orderCharWeight t (orderLogMean (2 * R)) (orderLogScale (2 * R))))
      atTop (𝓝 0) := by
    have hb := (tendsto_two_rpow_neg hc).const_mul (2 * K)
    rw [mul_zero] at hb
    apply squeeze_zero_norm' _ hb
    filter_upwards [eventually_ge_atTop N] with R hR
    rw [orderLogLaw_charFun]
    exact htr R hR _ fun M ↦ (norm_orderCharWeight _ _ _ M).le
  have hsum := hmodel.add herr
  rw [add_zero] at hsum
  apply hsum.congr'
  filter_upwards with R
  rw [evenOrderModelMeanC_orderCharWeight]
  ring

theorem orderLogCharFun_odd_tendsto (hT1 : T1) (t : ℝ) :
    Tendsto (fun R ↦ charFun (orderLogLaw (2 * R + 1)) t) atTop
      (𝓝 (Complex.exp ((-(t ^ 2 / 2) : ℝ) : ℂ))) := by
  obtain ⟨c, K, hc, hK, N, htr⟩ := odd_orderMeanC_transfer_of_T1 hT1
  obtain ⟨C, hC, NM, hmean⟩ := orderLogMean_odd_of_T1 hT1
  obtain ⟨NC, hratio⟩ := coefficient_ratio_le
  have h2R : Tendsto (fun R : ℕ ↦ 2 * R + 1) atTop atTop :=
    tendsto_atTop_mono (fun R ↦ show R ≤ _ by omega) tendsto_id
  have hmain : Tendsto (fun R : ℕ ↦ Complex.exp (((-(t / orderLogScale (2 * R + 1) *
      (orderLogMean (2 * R + 1) - Real.logb 2 3 - R / 2)) : ℝ) : ℂ) * Complex.I) *
        kernelRankCharFun (R - 1) (t / orderLogScale (2 * R + 1))) atTop
      (𝓝 (Complex.exp ((-(t ^ 2 / 2) : ℝ) : ℂ))) := by
    refine kernelRankCharFun_tendsto_of_bounded t (fun R ↦ R - 1)
      (fun R ↦ orderLogScale (2 * R + 1))
      (fun R ↦ orderLogMean (2 * R + 1) - Real.logb 2 3 - R / 2) (tendsto_sub_atTop_nat 1)
      ?_ ?_ ?_
    · refine Eventually.of_forall fun R ↦ ?_
      show 0 < orderLogScale (2 * R + 1)
      unfold orderLogScale
      positivity
    · refine ⟨464, ?_⟩
      filter_upwards [eventually_ge_atTop 2] with R hR
      show |saddleRadius (R - 1) ^ 2 - 24 * orderLogScale (2 * R + 1) ^ 2| ≤ 464
      rw [twentyfour_mul_orderLogScale_sq]
      obtain ⟨e1, e2⟩ := eta_odd_bounds R (by omega)
      obtain ⟨b1, b2⟩ := saddleRadius_scale_bounds (R - 1) (by omega)
      obtain ⟨p1, p2⟩ := abs_le.mp e1
      obtain ⟨q1, q2⟩ := abs_le.mp b1
      rw [abs_le]
      constructor <;> linarith
    · refine ⟨C + 200, ?_⟩
      filter_upwards [eventually_ge_atTop (NM + 2)] with R hR
      show |((R - 1 : ℕ) : ℝ) / 4 + saddleRadius (R - 1) ^ 2 / 24 - saddleRadius (R - 1) / 8 -
        (orderLogMean (2 * R + 1) - Real.logb 2 3 - R / 2)| ≤ C + 200
      have hm := hmean (2 * R + 1) (by omega) (odd_two_mul_add_one R)
      have hq := rpow_neg_quarter_le_one (by omega : 0 < 2 * R + 1)
      rw [sqrt_div_twelve] at hm
      obtain ⟨e1, e2⟩ := eta_odd_bounds R (by omega)
      obtain ⟨b1, b2⟩ := saddleRadius_scale_bounds (R - 1) (by omega)
      have hcast : ((2 * R + 1 : ℕ) : ℝ) = 2 * R + 1 := by push_cast; ring
      have hcast1 : ((R - 1 : ℕ) : ℝ) = R - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one]
      have hCq : C * ((2 * R + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤ C :=
        mul_le_of_le_one_right hC.le hq
      obtain ⟨m1, m2⟩ := abs_le.mp (hm.trans hCq)
      obtain ⟨p1, p2⟩ := abs_le.mp e1
      obtain ⟨p3, p4⟩ := abs_le.mp e2
      obtain ⟨q1, q2⟩ := abs_le.mp b1
      obtain ⟨q3, q4⟩ := abs_le.mp b2
      unfold orderLogMean
      rw [hcast1, abs_le]
      constructor <;> linarith
  have hu : Tendsto (fun R ↦ t / orderLogScale (2 * R + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (orderLogScale_tendsto h2R)
  have hD : Tendsto (fun R ↦ dimensionCharFun R (t / orderLogScale (2 * R + 1))) atTop (𝓝 1) :=
    dimensionCharFun_tendsto_one hu _
  have hY := hmain.mul hD
  rw [mul_one] at hY
  have hmix : Tendsto (fun R ↦
      oddOrderModelMeanC R (orderCharWeight t (orderLogMean (2 * R + 1))
          (orderLogScale (2 * R + 1))) -
        Complex.exp (((-(t / orderLogScale (2 * R + 1) *
          (orderLogMean (2 * R + 1) - Real.logb 2 3 - R / 2)) : ℝ) : ℂ) * Complex.I) *
          kernelRankCharFun (R - 1) (t / orderLogScale (2 * R + 1)) *
            dimensionCharFun R (t / orderLogScale (2 * R + 1))) atTop (𝓝 0) := by
    have hb : Tendsto (fun R ↦ 48 / saddleScale R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop saddleScale_tendsto_atTop
    apply squeeze_zero_norm' _ hb
    filter_upwards [eventually_ge_atTop (NC + 1)] with R hR
    have hc0 : (0 : ℝ) < criticalCoefficient R := by exact_mod_cast criticalCoefficient_pos R
    have hd0 : (0 : ℝ) < criticalCoefficient (R - 1) := by
      exact_mod_cast criticalCoefficient_pos (R - 1)
    have hl0 : 0 ≤ (criticalCoefficient R : ℝ) /
        ((criticalCoefficient R : ℝ) + criticalCoefficient (R - 1) / 6) := by positivity
    rw [oddOrderModelMeanC_orderCharWeight, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hl0]
    have hX := norm_charProduct_le_one R R
      (-(t / orderLogScale (2 * R + 1) * (orderLogMean (2 * R + 1) - 0 - R / 2)))
      (t / orderLogScale (2 * R + 1))
    have hY' := norm_charProduct_le_one (R - 1) R
      (-(t / orderLogScale (2 * R + 1) * (orderLogMean (2 * R + 1) - Real.logb 2 3 - R / 2)))
      (t / orderLogScale (2 * R + 1))
    have hXY := (norm_sub_le _ _).trans (add_le_add hX hY')
    have h1 : (criticalCoefficient R : ℝ) /
        ((criticalCoefficient R : ℝ) + criticalCoefficient (R - 1) / 6) ≤
          (criticalCoefficient R : ℝ) / (criticalCoefficient (R - 1) / 6) :=
      div_le_div_of_nonneg_left hc0.le (by positivity) (by linarith)
    have h2 : (criticalCoefficient R : ℝ) / (criticalCoefficient (R - 1) / 6) =
        6 * ((criticalCoefficient R : ℝ) / criticalCoefficient (R - 1)) := by
      rw [div_div_eq_mul_div]
      ring
    have h3 := hratio R (by omega)
    have hlam : (criticalCoefficient R : ℝ) /
        ((criticalCoefficient R : ℝ) + criticalCoefficient (R - 1) / 6) ≤ 24 / saddleScale R := by
      rw [h2] at h1
      calc _ ≤ 6 * ((criticalCoefficient R : ℝ) / criticalCoefficient (R - 1)) := h1
        _ ≤ 6 * (4 / saddleScale R) := by linarith
        _ = 24 / saddleScale R := by ring
    calc _ ≤ 24 / saddleScale R * (1 + 1) :=
          mul_le_mul hlam hXY (norm_nonneg _) (div_nonneg (by norm_num) (saddleScale_nonneg R))
      _ = 48 / saddleScale R := by ring
  have herr : Tendsto (fun R ↦ charFun (orderLogLaw (2 * R + 1)) t -
      oddOrderModelMeanC R (orderCharWeight t (orderLogMean (2 * R + 1))
        (orderLogScale (2 * R + 1)))) atTop (𝓝 0) := by
    have hb := (tendsto_two_rpow_neg hc).const_mul (2 * K)
    rw [mul_zero] at hb
    apply squeeze_zero_norm' _ hb
    filter_upwards [eventually_ge_atTop N] with R hR
    rw [orderLogLaw_charFun]
    exact htr R hR _ fun M ↦ (norm_orderCharWeight _ _ _ M).le
  have hsum := (hY.add hmix).add herr
  rw [add_zero, add_zero] at hsum
  apply hsum.congr'
  filter_upwards with R
  ring

/-- If T1 holds, then `orderLogLaw n` converges weakly to the standard normal distribution. -/
theorem tendsto_orderLogLaw_of_T1 (hT1 : T1) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n ↦ ⟨orderLogLaw n, inferInstance⟩) atTop
      (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  show Tendsto (fun n ↦ charFun (orderLogLaw n) t) atTop (𝓝 (charFun (gaussianReal 0 1) t))
  rw [charFun_gaussianReal_zero_one]
  exact tendsto_of_even_odd (orderLogCharFun_even_tendsto hT1 t)
    (orderLogCharFun_odd_tendsto hT1 t)

/-- **The limit law.** If T1 holds, then `(log₂ |H| - E[log₂ |H|]) / (n/12)^{1/4}`, for a
uniform random subgroup `H` of `S_n`, converges in distribution to a standard normal variable. -/
theorem orderLogLimitLaw_of_T1 (hT1 : T1) :
    ∃ μ : ℕ → ProbabilityMeasure ℝ,
      (∀ n : ℕ, (μ n : Measure ℝ) = (subgroupCount n : ℝ≥0∞)⁻¹ •
        Measure.sum (fun H : Subgroup (Equiv.Perm (Fin n)) ↦
          Measure.dirac ((Real.logb 2 (Nat.card H) -
              (∑ᶠ K : Subgroup (Equiv.Perm (Fin n)), Real.logb 2 (Nat.card K)) /
                subgroupCount n) / ((n : ℝ) / 12) ^ (1 / 4 : ℝ)))) ∧
      Tendsto μ atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) :=
  ⟨fun n ↦ ⟨orderLogLaw n, inferInstance⟩, fun _ ↦ rfl, tendsto_orderLogLaw_of_T1 hT1⟩

end SymmetricSubgroupAsymptotics
