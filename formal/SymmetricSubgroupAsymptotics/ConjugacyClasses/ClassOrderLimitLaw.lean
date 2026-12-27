module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassKernelRankLimitLaw
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassOrderStatistics
public import SymmetricSubgroupAsymptotics.GroupTheory.OrderLimitLaw

@[expose] public section

/-!
# The class limit law of `log₂ |G|`

Let `G` be a uniform random conjugacy class of subgroups of `S_n`, and let `classOrderLogLaw n`
be the distribution of `(log₂ |G| - E[log₂ |G|]) / (49n/384)^{1/4}`. If the class form of T1
holds, then `classOrderLogLaw n` converges weakly to the standard normal distribution
(`tendsto_classOrderLogLaw_of_classT1`). `classOrderLogLimitLaw_of_classT1` states this with the
definitions unfolded.

As for the labelled law in `GroupTheory/OrderLimitLaw.lean`, the characteristic function is
that of the class model up to `O(2^{-cn})`, by the class transfer theorems applied to the real
and imaginary parts. In the model it factors into the class characteristic function of
`t = d₈ + e₈`, which is asymptotically normal with variance `7ρ²/96`
(`classKernelRankCharFun_tendsto`), and that of `dim W`, whose variance is bounded. Since
`96 ((49n/384)^{1/4})² = 7 (24n)^{1/4}²`, the scale matches. For odd `n` the part of rank `R` of
the mixture has weight at most `c̃_R/c̃_{R-1} = O(n^{-1/4})`.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology ENNReal
open Filter MeasureTheory ProbabilityTheory

namespace SymmetricSubgroupAsymptotics

open OrderMoments

/-! ### Class sums as sums over the classes -/

/-- The class sum of an invariant is its sum over the conjugacy classes of subgroups. -/
theorem classInvariantSum_eq_finsum_classes (n : ℕ) {f : ∀ (G : Type) [Group G], ℝ}
    (hf : IsGroupInvariant f) :
    classInvariantSum n f = ∑ᶠ q : SubgroupConjClasses (Fin n), f q.out := by
  classical
  have h := sum_classTerm_mul_eq (X := Fin n) (fun _ ↦ True) (fun _ _ _ ↦ trivial) hf
  have hL : classInvariantSum n f =
      ∑ᶠ H : {H : Subgroup (Equiv.Perm (Fin n)) // True}, classTerm 0 H.1 * f H.1 := by
    unfold classInvariantSum
    exact (finsum_comp_equiv (Equiv.subtypeUnivEquiv
      (fun _ : Subgroup (Equiv.Perm (Fin n)) ↦ trivial))
      (f := fun H : Subgroup (Equiv.Perm (Fin n)) ↦ classTerm 0 H * f H)).symm
  have huniv : familyClasses (fun _ : Subgroup (Equiv.Perm (Fin n)) ↦ True) = Set.univ := by
    ext c
    simp only [Set.mem_univ, iff_true]
    exact ⟨c.out, trivial, Quotient.out_eq c⟩
  rw [hL]
  refine h.trans ?_
  rw [huniv]
  exact finsum_comp_equiv (Equiv.Set.univ (SubgroupConjClasses (Fin n)))
    (f := fun q : SubgroupConjClasses (Fin n) ↦ f q.out)

theorem classFinsum_div_re (n : ℕ) (g : ℕ → ℂ) :
    ((∑ᶠ q : SubgroupConjClasses (Fin n), g (Nat.card q.out)) / (subgroupClassCount n : ℂ)).re =
      classInvariantSum n (orderInvariant fun M ↦ (g M).re) / subgroupClassCount n := by
  rw [finsum_div_natCast_re,
    classInvariantSum_eq_finsum_classes n (isGroupInvariant_orderInvariant _)]
  rfl

theorem classFinsum_div_im (n : ℕ) (g : ℕ → ℂ) :
    ((∑ᶠ q : SubgroupConjClasses (Fin n), g (Nat.card q.out)) / (subgroupClassCount n : ℂ)).im =
      classInvariantSum n (orderInvariant fun M ↦ (g M).im) / subgroupClassCount n := by
  rw [finsum_div_natCast_im,
    classInvariantSum_eq_finsum_classes n (isGroupInvariant_orderInvariant _)]
  rfl

/-! ### The class model with complex test functions -/

theorem evenClassInvariantModelMean_orderInvariant (R : ℕ) (g : ℕ → ℝ) :
    evenClassInvariantModelMean R (orderInvariant g) =
      (∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) * ∑ k ∈ Finset.range (R + 1),
          (binaryGaussianCoefficient R k : ℝ) * g (2 ^ (p.kernelRank + k))) /
        ((binarySubspaceCount R : ℝ) * classCoefficient R) := by
  unfold evenClassInvariantModelMean
  rw [binarySubspaceCount_eq_gaussianSum_real]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [criticalProfileModelSum_orderInvariant p ((mem_criticalProfiles R p).mp hp)]

theorem oddClassOrderModelMean_eq (R : ℕ) (hR : 0 < R) (g : ℕ → ℝ) :
    oddClassOrderModelMean R g =
      (∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) * ∑ k ∈ Finset.range (R + 1),
          (binaryGaussianCoefficient R k : ℝ) * g (2 ^ (p.kernelRank + k)) +
        ∑ p ∈ criticalProfiles (R - 1), (p.classWeight : ℝ) * ∑ k ∈ Finset.range (R + 1),
          (binaryGaussianCoefficient R k : ℝ) * g (3 * 2 ^ (p.kernelRank + k))) /
        ((binarySubspaceCount R : ℝ) * (classCoefficient R + classCoefficient (R - 1))) := by
  unfold oddClassOrderModelMean
  rw [binarySubspaceCount_eq_gaussianSum_real]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [criticalProfileModelSum_orderInvariant p ((mem_criticalProfiles R p).mp hp)]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hrank : p.addC2.rank = R := by
      rw [CriticalProfile.addC2_rank, (mem_criticalProfiles _ p).mp hp]
      omega
    rw [criticalProfileModelSum_orderInvariant p.addC2 hrank]
    rfl

/-- `evenClassInvariantModelMean` of a function of the order, for complex functions. -/
def evenClassOrderModelMeanC (R : ℕ) (g : ℕ → ℂ) : ℂ :=
  (∑ p ∈ criticalProfiles R, ((p.classWeight : ℝ) : ℂ) * ∑ k ∈ Finset.range (R + 1),
      ((binaryGaussianCoefficient R k : ℝ) : ℂ) * g (2 ^ (p.kernelRank + k))) /
    (((binarySubspaceCount R : ℝ) * classCoefficient R : ℝ) : ℂ)

/-- `oddClassOrderModelMean` for complex functions. -/
def oddClassOrderModelMeanC (R : ℕ) (g : ℕ → ℂ) : ℂ :=
  (∑ p ∈ criticalProfiles R, ((p.classWeight : ℝ) : ℂ) * ∑ k ∈ Finset.range (R + 1),
      ((binaryGaussianCoefficient R k : ℝ) : ℂ) * g (2 ^ (p.kernelRank + k)) +
    ∑ p ∈ criticalProfiles (R - 1), ((p.classWeight : ℝ) : ℂ) * ∑ k ∈ Finset.range (R + 1),
      ((binaryGaussianCoefficient R k : ℝ) : ℂ) * g (3 * 2 ^ (p.kernelRank + k))) /
    (((binarySubspaceCount R : ℝ) * (classCoefficient R + classCoefficient (R - 1)) : ℝ) : ℂ)

theorem evenClassOrderModelMeanC_re (R : ℕ) (g : ℕ → ℂ) :
    (evenClassOrderModelMeanC R g).re =
      evenClassInvariantModelMean R (orderInvariant fun M ↦ (g M).re) := by
  rw [evenClassInvariantModelMean_orderInvariant]
  unfold evenClassOrderModelMeanC
  simp only [Complex.div_ofReal_re, Complex.re_sum, Complex.re_ofReal_mul]

theorem evenClassOrderModelMeanC_im (R : ℕ) (g : ℕ → ℂ) :
    (evenClassOrderModelMeanC R g).im =
      evenClassInvariantModelMean R (orderInvariant fun M ↦ (g M).im) := by
  rw [evenClassInvariantModelMean_orderInvariant]
  unfold evenClassOrderModelMeanC
  simp only [Complex.div_ofReal_im, Complex.im_sum, Complex.im_ofReal_mul]

theorem oddClassOrderModelMeanC_re (R : ℕ) (hR : 0 < R) (g : ℕ → ℂ) :
    (oddClassOrderModelMeanC R g).re = oddClassOrderModelMean R (fun M ↦ (g M).re) := by
  rw [oddClassOrderModelMean_eq R hR]
  unfold oddClassOrderModelMeanC
  simp only [Complex.div_ofReal_re, Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul]

theorem oddClassOrderModelMeanC_im (R : ℕ) (hR : 0 < R) (g : ℕ → ℂ) :
    (oddClassOrderModelMeanC R g).im = oddClassOrderModelMean R (fun M ↦ (g M).im) := by
  rw [oddClassOrderModelMean_eq R hR]
  unfold oddClassOrderModelMeanC
  simp only [Complex.div_ofReal_im, Complex.add_im, Complex.im_sum, Complex.im_ofReal_mul]

/-- `even_classInvariantMean_transfer_of_classT1` for complex functions of the order bounded by
`1`. -/
theorem even_classOrderMeanC_transfer_of_classT1 (hT : ClassT1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R → ∀ g : ℕ → ℂ, (∀ M, ‖g M‖ ≤ 1) →
      ‖(∑ᶠ q : SubgroupConjClasses (Fin (2 * R)), g (Nat.card q.out)) /
            (subgroupClassCount (2 * R) : ℂ) - evenClassOrderModelMeanC R g‖ ≤
        2 * K * (2 : ℝ) ^ (-c * R) := by
  obtain ⟨c, K, hc, hK, N, htr⟩ := even_classInvariantMean_transfer_of_classT1 hT
  refine ⟨c, K, hc, hK, N, fun R hR g hg ↦ ?_⟩
  have h1 := htr R hR (isGroupInvariant_orderInvariant fun M ↦ (g M).re) 1
    (orderInvariant_bound _ 1 (fun M _ _ ↦ (Complex.abs_re_le_norm _).trans (hg M))
      (le_refl (2 * R).factorial))
  have h2 := htr R hR (isGroupInvariant_orderInvariant fun M ↦ (g M).im) 1
    (orderInvariant_bound _ 1 (fun M _ _ ↦ (Complex.abs_im_le_norm _).trans (hg M))
      (le_refl (2 * R).factorial))
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, classFinsum_div_re, classFinsum_div_im,
    evenClassOrderModelMeanC_re, evenClassOrderModelMeanC_im]
  linarith

/-- `odd_classOrderMean_transfer_of_classT1` for complex functions bounded by `1`. -/
theorem odd_classOrderMeanC_transfer_of_classT1 (hT : ClassT1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R → ∀ g : ℕ → ℂ, (∀ M, ‖g M‖ ≤ 1) →
      ‖(∑ᶠ q : SubgroupConjClasses (Fin (2 * R + 1)), g (Nat.card q.out)) /
            (subgroupClassCount (2 * R + 1) : ℂ) - oddClassOrderModelMeanC R g‖ ≤
        2 * K * (2 : ℝ) ^ (-c * R) := by
  obtain ⟨c, K, hc, hK, N, htr⟩ := odd_classOrderMean_transfer_of_classT1 hT
  refine ⟨c, K, hc, hK, max N 1, fun R hR g hg ↦ ?_⟩
  have hR0 : 0 < R := by omega
  have h1 := htr R (by omega) (fun M ↦ (g M).re) 1
    (fun M _ _ ↦ (Complex.abs_re_le_norm _).trans (hg M))
  have h2 := htr R (by omega) (fun M ↦ (g M).im) 1
    (fun M _ _ ↦ (Complex.abs_im_le_norm _).trans (hg M))
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, classFinsum_div_re, classFinsum_div_im,
    oddClassOrderModelMeanC_re R hR0, oddClassOrderModelMeanC_im R hR0]
  linarith

/-! ### Factorization of the class model -/

theorem norm_classKernelRankCharFun_le_one (r : ℕ) (u : ℝ) :
    ‖classKernelRankCharFun r u‖ ≤ 1 := by
  have hc := classCoefficient_pos r
  unfold classKernelRankCharFun
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, div_le_one hc]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ ↦ ?_))
  have hw : (0 : ℝ) ≤ (p.classWeight : ℝ) := by
    unfold CriticalProfile.classWeight
    push_cast
    positivity
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_ratCast, abs_of_nonneg hw]

theorem norm_classCharProduct_le_one (r R : ℕ) (x u : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) * classKernelRankCharFun r u * dimensionCharFun R u‖ ≤
      1 := by
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact mul_le_one₀ (norm_classKernelRankCharFun_le_one r u) (norm_nonneg _)
    (norm_dimensionCharFun_le_one R u)

private theorem class_sum_sum_factor {ι κ : Type*} (s : Finset ι) (t : Finset κ) (w : ι → ℂ)
    (c : κ → ℂ) (E : ℂ) (f : ι → ℂ) (h : κ → ℂ) :
    ∑ p ∈ s, w p * ∑ j ∈ t, c j * (E * f p * h j) =
      E * (∑ p ∈ s, w p * f p) * ∑ j ∈ t, c j * h j := by
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- A class model sum factors into the characteristic functions of `t` and of `dim W`. -/
theorem classModelSum_eq (r R : ℕ) (f : ℕ → ℕ) (ℓ t m τ : ℝ)
    (hf : ∀ k, Real.logb 2 (f k : ℝ) = ℓ + k) :
    ∑ p ∈ criticalProfiles r, ((p.classWeight : ℝ) : ℂ) * ∑ j ∈ Finset.range (R + 1),
      ((binaryGaussianCoefficient R j : ℝ) : ℂ) * orderCharWeight t m τ (f (p.kernelRank + j)) =
    ((classCoefficient r : ℝ) : ℂ) * ((binarySubspaceCount R : ℝ) : ℂ) *
      (Complex.exp (((-(t / τ * (m - ℓ - R / 2)) : ℝ) : ℂ) * Complex.I) *
        classKernelRankCharFun r (t / τ) * dimensionCharFun R (t / τ)) := by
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
  rw [class_sum_sum_factor]
  unfold classKernelRankCharFun dimensionCharFun
  have hC : (classCoefficient r : ℂ) ≠ 0 := by exact_mod_cast (classCoefficient_pos r).ne'
  have hG : (binarySubspaceCount R : ℂ) ≠ 0 := by
    exact_mod_cast (binarySubspaceCount_pos R).ne'
  simp only [Complex.ofReal_ratCast, Complex.ofReal_natCast]
  field_simp

theorem evenClassOrderModelMeanC_orderCharWeight (R : ℕ) (t m τ : ℝ) :
    evenClassOrderModelMeanC R (orderCharWeight t m τ) =
      Complex.exp (((-(t / τ * (m - 0 - R / 2)) : ℝ) : ℂ) * Complex.I) *
        classKernelRankCharFun R (t / τ) * dimensionCharFun R (t / τ) := by
  unfold evenClassOrderModelMeanC
  rw [classModelSum_eq R R (fun k ↦ 2 ^ k) 0 t m τ fun k ↦ by
    show Real.logb 2 ((2 ^ k : ℕ) : ℝ) = 0 + k
    rw [logb_two_pow_cast, zero_add]]
  have hC : ((classCoefficient R : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (classCoefficient_pos R).ne'
  have hG : ((binarySubspaceCount R : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (binarySubspaceCount_pos R).ne'
  rw [Complex.ofReal_mul, mul_comm ((binarySubspaceCount R : ℝ) : ℂ),
    mul_div_cancel_left₀ _ (mul_ne_zero hC hG)]

private theorem class_mixture_eq (a b G : ℝ) (ha : 0 < a) (hb : 0 < b) (hG : 0 < G) (X Y : ℂ) :
    ((a : ℂ) * (G : ℂ) * X + (b : ℂ) * (G : ℂ) * Y) / ((G * (a + b) : ℝ) : ℂ) - Y =
      ((a / (a + b) : ℝ) : ℂ) * (X - Y) := by
  have h1 : ((a + b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hG' : (G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG.ne'
  push_cast at h1 ⊢
  field_simp
  ring

/-- The odd class model is the model of rank `R - 1`, with an orbit of length `3`, up to a term of
weight `c̃_R / (c̃_R + c̃_{R-1})`. -/
theorem oddClassOrderModelMeanC_orderCharWeight (R : ℕ) (t m τ : ℝ) :
    oddClassOrderModelMeanC R (orderCharWeight t m τ) -
        Complex.exp (((-(t / τ * (m - Real.logb 2 3 - R / 2)) : ℝ) : ℂ) * Complex.I) *
          classKernelRankCharFun (R - 1) (t / τ) * dimensionCharFun R (t / τ) =
      ((classCoefficient R / (classCoefficient R + classCoefficient (R - 1)) : ℝ) : ℂ) *
        (Complex.exp (((-(t / τ * (m - 0 - R / 2)) : ℝ) : ℂ) * Complex.I) *
            classKernelRankCharFun R (t / τ) * dimensionCharFun R (t / τ) -
          Complex.exp (((-(t / τ * (m - Real.logb 2 3 - R / 2)) : ℝ) : ℂ) * Complex.I) *
            classKernelRankCharFun (R - 1) (t / τ) * dimensionCharFun R (t / τ)) := by
  unfold oddClassOrderModelMeanC
  rw [classModelSum_eq R R (fun k ↦ 2 ^ k) 0 t m τ fun k ↦ by
      show Real.logb 2 ((2 ^ k : ℕ) : ℝ) = 0 + k
      rw [logb_two_pow_cast, zero_add],
    classModelSum_eq (R - 1) R (fun k ↦ 3 * 2 ^ k) (Real.logb 2 3) t m τ fun k ↦ by
      show Real.logb 2 ((3 * 2 ^ k : ℕ) : ℝ) = Real.logb 2 3 + k
      exact logb_three_mul_two_pow_cast k]
  exact class_mixture_eq _ _ _ (classCoefficient_pos R) (classCoefficient_pos (R - 1))
    (by exact_mod_cast binarySubspaceCount_pos R) _ _

/-! ### The class law of `log₂ |G|` -/

/-- The mean of `log₂ |G|` over the conjugacy classes of subgroups `G` of `S_n`. -/
def classOrderLogMean (n : ℕ) : ℝ :=
  (∑ᶠ q : SubgroupConjClasses (Fin n), Real.logb 2 (Nat.card q.out)) / subgroupClassCount n

/-- The scale `(49n/384)^{1/4}`, the asymptotic standard deviation of `log₂ |G|` over the
classes. -/
def classOrderLogScale (n : ℕ) : ℝ := (49 * (n : ℝ) / 384) ^ (1 / 4 : ℝ)

/-- The distribution of `(log₂ |G| - E[log₂ |G|]) / (49n/384)^{1/4}` for a uniform random
conjugacy class of subgroups `G` of `S_n`. -/
def classOrderLogLaw (n : ℕ) : Measure ℝ :=
  (subgroupClassCount n : ℝ≥0∞)⁻¹ • Measure.sum (fun q : SubgroupConjClasses (Fin n) ↦
    Measure.dirac ((Real.logb 2 (Nat.card q.out) - classOrderLogMean n) / classOrderLogScale n))

instance classOrderLogLaw.isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (classOrderLogLaw n) := by
  haveI : Nonempty (SubgroupConjClasses (Fin n)) := ⟨subgroupConjClass ⊥⟩
  unfold classOrderLogLaw subgroupClassCount
  exact isProbabilityMeasure_empirical _

theorem classOrderLogLaw_charFun (n : ℕ) (t : ℝ) :
    charFun (classOrderLogLaw n) t =
      (∑ᶠ q : SubgroupConjClasses (Fin n),
          orderCharWeight t (classOrderLogMean n) (classOrderLogScale n) (Nat.card q.out)) /
        (subgroupClassCount n : ℂ) := by
  unfold classOrderLogLaw subgroupClassCount
  exact charFun_empirical _ t

theorem classOrderLogMean_eq (n : ℕ) :
    classOrderLogMean n =
      classInvariantSum n (orderInvariant fun M ↦ Real.logb 2 M) / subgroupClassCount n := by
  unfold classOrderLogMean
  rw [classInvariantSum_eq_finsum_classes n (isGroupInvariant_orderInvariant _)]
  rfl

/-! ### Scales -/

/-- `96 τ² = 7 η²` with `τ = (49n/384)^{1/4}` and `η = (24n)^{1/4}`. -/
theorem ninetysix_mul_classOrderLogScale_sq (n : ℕ) :
    96 * classOrderLogScale n ^ 2 = 7 * ((24 * (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 := by
  have hτ4 : classOrderLogScale n ^ 4 = 49 * (n : ℝ) / 384 := by
    unfold classOrderLogScale
    exact rpow_quarter_pow_four (by positivity)
  have hη4 := eta24_pow_four n
  have h1 : 0 ≤ 96 * classOrderLogScale n ^ 2 := by positivity
  have h2 : 0 ≤ 7 * ((24 * (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 := by positivity
  apply (pow_left_inj₀ h1 h2 two_ne_zero).mp
  have e1 : (96 * classOrderLogScale n ^ 2) ^ 2 = 9216 * classOrderLogScale n ^ 4 := by ring
  have e2 : (7 * ((24 * (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 2) ^ 2 =
      49 * ((24 * (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 := by ring
  rw [e1, e2, hτ4, hη4]
  ring

/-- The saddle point `ρ_R` of the class quartic is within `O(1)` of the scale `L_R`. -/
theorem classRadius_scale_bounds :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ R : ℕ, N ≤ R →
      |weightedRadius 1 R ^ 2 - weightedScale 1 R ^ 2| ≤ 164 ∧
        |weightedRadius 1 R - weightedScale 1 R| ≤ 7 := by
  obtain ⟨N, hN, h⟩ := classRadius_expansion
  refine ⟨N, hN, fun R hR ↦ ?_⟩
  obtain ⟨h8, -, h1, h2⟩ := h R hR
  have hcr : classRadius R = weightedRadius 1 R / 2 := rfl
  rw [hcr] at h1 h2
  have hL : 0 < weightedScale 1 R := by linarith
  have e1 : 28 / weightedScale 1 R ≤ 7 / 2 := by rw [div_le_iff₀ hL]; linarith
  have e2 : 300 / weightedScale 1 R ≤ 75 / 2 := by rw [div_le_iff₀ hL]; linarith
  obtain ⟨a1, a2⟩ := abs_le.mp (h1.trans e1)
  obtain ⟨b1, b2⟩ := abs_le.mp (h2.trans e2)
  constructor
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-- For `n = 2R + 1`, `η = (24n)^{1/4}` is close to `L_{R-1}`. -/
theorem classEta_odd_bounds (R : ℕ) (hR : 1 ≤ R) :
    |((24 * ((2 * R + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 - weightedScale 1 (R - 1) ^ 2| ≤ 72 ∧
      |(24 * ((2 * R + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) - weightedScale 1 (R - 1)| ≤ 72 := by
  have hη4 := eta24_pow_four (2 * R + 1)
  have hξ4 := classScale_pow_four (R - 1)
  have hη1 : 1 ≤ (24 * ((2 * R + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) :=
    (one_le_rpow_quarter (by omega)).trans (rpow_quarter_le_eta24 _)
  have hd : ((24 * ((2 * R + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 - weightedScale 1 (R - 1) ^ 4 =
      72 := by
    rw [hη4, hξ4, Nat.cast_sub hR]
    push_cast
    ring
  have h1 := sq_sub_sq_le_of_pow_four (by linarith) (weightedScale_nonneg _ _) hd
  have h2 := sub_le_of_pow_four (by linarith) (weightedScale_nonneg _ _) hd
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 72)] at h1 h2
  have h3 : 72 / ((24 * ((2 * R + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 ≤ 72 :=
    div_le_self (by norm_num) (one_le_pow₀ hη1)
  have h4 : 72 / ((24 * ((2 * R + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) ^ 3 ≤ 72 :=
    div_le_self (by norm_num) (one_le_pow₀ hη1)
  exact ⟨h1.trans h3, h2.trans h4⟩

theorem classOrderLogScale_tendsto {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun i ↦ classOrderLogScale (n i)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp
    (((tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop (by norm_num : (0 : ℝ) < 49)).atTop_div_const
      (by norm_num))

/-- `classKernelRankCharFun_tendsto` with `96τ² = 7ρ² + O(1)`. -/
theorem classKernelRankCharFun_tendsto_of_bounded (s : ℝ) (r : ℕ → ℕ) (τ a : ℕ → ℝ)
    (hr : Tendsto r atTop atTop) (hτ0 : ∀ᶠ i in atTop, 0 < τ i)
    (hτ : ∃ K : ℝ, ∀ᶠ i in atTop, |7 * weightedRadius 1 (r i) ^ 2 - 96 * τ i ^ 2| ≤ K)
    (ha : ∃ K : ℝ, ∀ᶠ i in atTop,
      |(r i : ℝ) / 4 + 5 * weightedRadius 1 (r i) ^ 2 / 48 - weightedRadius 1 (r i) / 8 - a i| ≤
        K) :
    Tendsto (fun i ↦ Complex.exp (((-(s / τ i * a i) : ℝ) : ℂ) * Complex.I) *
      classKernelRankCharFun (r i) (s / τ i)) atTop
        (𝓝 (Complex.exp ((-(s ^ 2 / 2) : ℝ) : ℂ))) := by
  refine classKernelRankCharFun_tendsto s r τ a hr hτ0 ?_ ha
  obtain ⟨K, hK⟩ := hτ
  have hρ2 : Tendsto (fun i ↦ 7 * weightedRadius 1 (r i) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_classRadius_atTop.comp hr)).const_mul_atTop
      (by norm_num)
  have hT : Tendsto (fun i ↦ 96 * τ i ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-K) hρ2)
    filter_upwards [hK] with i hi
    linarith [(abs_le.mp hi).2]
  have hz : Tendsto (fun i ↦ (7 * weightedRadius 1 (r i) ^ 2 - 96 * τ i ^ 2) / (96 * τ i ^ 2))
      atTop (𝓝 0) := by
    have hb : Tendsto (fun i ↦ |K| / (96 * τ i ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hT
    apply squeeze_zero_norm' _ hb
    filter_upwards [hK, hτ0] with i hi hτi
    have hpos : 0 < 96 * τ i ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (hi.trans (le_abs_self K)) hpos.le
  have h := hz.const_add 1
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [hτ0] with i hτi
  have hpos : 0 < 96 * τ i ^ 2 := by positivity
  rw [sub_div, div_self hpos.ne']
  ring

/-! ### Convergence of the characteristic functions -/

theorem classOrderLogCharFun_even_tendsto (hT : ClassT1) (t : ℝ) :
    Tendsto (fun R ↦ charFun (classOrderLogLaw (2 * R)) t) atTop
      (𝓝 (Complex.exp ((-(t ^ 2 / 2) : ℝ) : ℂ))) := by
  obtain ⟨c, K, hc, hK, N, htr⟩ := even_classOrderMeanC_transfer_of_classT1 hT
  obtain ⟨C, hC, NM, hmean⟩ := classOrderLogMean_even_of_classT1 hT
  obtain ⟨NR, hNR, hrad⟩ := classRadius_scale_bounds
  have h2R : Tendsto (fun R : ℕ ↦ 2 * R) atTop atTop :=
    tendsto_atTop_mono (fun R ↦ show R ≤ _ by omega) tendsto_id
  have hmain : Tendsto (fun R : ℕ ↦ Complex.exp (((-(t / classOrderLogScale (2 * R) *
      (classOrderLogMean (2 * R) - 0 - R / 2)) : ℝ) : ℂ) * Complex.I) *
        classKernelRankCharFun R (t / classOrderLogScale (2 * R))) atTop
      (𝓝 (Complex.exp ((-(t ^ 2 / 2) : ℝ) : ℂ))) := by
    refine classKernelRankCharFun_tendsto_of_bounded t (fun R ↦ R)
      (fun R ↦ classOrderLogScale (2 * R)) (fun R ↦ classOrderLogMean (2 * R) - 0 - R / 2)
      tendsto_id ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with R hR
      show 0 < classOrderLogScale (2 * R)
      unfold classOrderLogScale
      exact Real.rpow_pos_of_pos (div_pos (mul_pos (by norm_num)
        (by exact_mod_cast (by omega : 0 < 2 * R))) (by norm_num)) _
    · refine ⟨7 * 164, ?_⟩
      filter_upwards [eventually_ge_atTop NR] with R hR
      show |7 * weightedRadius 1 R ^ 2 - 96 * classOrderLogScale (2 * R) ^ 2| ≤ 7 * 164
      rw [ninetysix_mul_classOrderLogScale_sq, ← even_classScale]
      obtain ⟨b1, -⟩ := hrad R hR
      obtain ⟨c1, c2⟩ := abs_le.mp b1
      rw [abs_le]
      constructor <;> linarith
    · refine ⟨C + 30, ?_⟩
      filter_upwards [eventually_ge_atTop (NM + NR + 1)] with R hR
      show |(R : ℝ) / 4 + 5 * weightedRadius 1 R ^ 2 / 48 - weightedRadius 1 R / 8 -
        (classOrderLogMean (2 * R) - 0 - R / 2)| ≤ C + 30
      have hm := hmean (2 * R) (by omega) (even_two_mul R)
      have hq := rpow_neg_quarter_le_one (by omega : 0 < 2 * R)
      rw [sqrt_div_six, quarter_three_halves, ← even_classScale] at hm
      obtain ⟨b1, b2⟩ := hrad R (by omega)
      have hcast : ((2 * R : ℕ) : ℝ) = 2 * R := by push_cast; ring
      have hCq : C * ((2 * R : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤ C := mul_le_of_le_one_right hC.le hq
      obtain ⟨m1, m2⟩ := abs_le.mp (hm.trans hCq)
      obtain ⟨c1, c2⟩ := abs_le.mp b1
      obtain ⟨d1, d2⟩ := abs_le.mp b2
      rw [classOrderLogMean_eq, abs_le]
      constructor <;> linarith
  have hu : Tendsto (fun R ↦ t / classOrderLogScale (2 * R)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (classOrderLogScale_tendsto h2R)
  have hD : Tendsto (fun R ↦ dimensionCharFun R (t / classOrderLogScale (2 * R))) atTop
      (𝓝 1) :=
    dimensionCharFun_tendsto_one hu _
  have hmodel := hmain.mul hD
  rw [mul_one] at hmodel
  have herr : Tendsto (fun R ↦ charFun (classOrderLogLaw (2 * R)) t -
      evenClassOrderModelMeanC R (orderCharWeight t (classOrderLogMean (2 * R))
        (classOrderLogScale (2 * R)))) atTop (𝓝 0) := by
    have hb := (tendsto_two_rpow_neg hc).const_mul (2 * K)
    rw [mul_zero] at hb
    apply squeeze_zero_norm' _ hb
    filter_upwards [eventually_ge_atTop N] with R hR
    rw [classOrderLogLaw_charFun]
    exact htr R hR _ fun M ↦ (norm_orderCharWeight _ _ _ M).le
  have hsum := hmodel.add herr
  rw [add_zero] at hsum
  apply hsum.congr'
  filter_upwards with R
  rw [evenClassOrderModelMeanC_orderCharWeight]
  ring

theorem classOrderLogCharFun_odd_tendsto (hT : ClassT1) (t : ℝ) :
    Tendsto (fun R ↦ charFun (classOrderLogLaw (2 * R + 1)) t) atTop
      (𝓝 (Complex.exp ((-(t ^ 2 / 2) : ℝ) : ℂ))) := by
  obtain ⟨c, K, hc, hK, N, htr⟩ := odd_classOrderMeanC_transfer_of_classT1 hT
  obtain ⟨C, hC, NM, hmean⟩ := classOrderLogMean_odd_of_classT1 hT
  obtain ⟨NR, hNR, hrad⟩ := classRadius_scale_bounds
  obtain ⟨NC, hratio⟩ := classCoefficient_ratio_le_scale
  have h2R : Tendsto (fun R : ℕ ↦ 2 * R + 1) atTop atTop :=
    tendsto_atTop_mono (fun R ↦ show R ≤ _ by omega) tendsto_id
  have hmain : Tendsto (fun R : ℕ ↦ Complex.exp (((-(t / classOrderLogScale (2 * R + 1) *
      (classOrderLogMean (2 * R + 1) - Real.logb 2 3 - R / 2)) : ℝ) : ℂ) * Complex.I) *
        classKernelRankCharFun (R - 1) (t / classOrderLogScale (2 * R + 1))) atTop
      (𝓝 (Complex.exp ((-(t ^ 2 / 2) : ℝ) : ℂ))) := by
    refine classKernelRankCharFun_tendsto_of_bounded t (fun R ↦ R - 1)
      (fun R ↦ classOrderLogScale (2 * R + 1))
      (fun R ↦ classOrderLogMean (2 * R + 1) - Real.logb 2 3 - R / 2) (tendsto_sub_atTop_nat 1)
      ?_ ?_ ?_
    · refine Eventually.of_forall fun R ↦ ?_
      show 0 < classOrderLogScale (2 * R + 1)
      unfold classOrderLogScale
      positivity
    · refine ⟨7 * 236, ?_⟩
      filter_upwards [eventually_ge_atTop (NR + 1)] with R hR
      show |7 * weightedRadius 1 (R - 1) ^ 2 - 96 * classOrderLogScale (2 * R + 1) ^ 2| ≤ 7 * 236
      rw [ninetysix_mul_classOrderLogScale_sq]
      obtain ⟨e1, -⟩ := classEta_odd_bounds R (by omega)
      obtain ⟨b1, -⟩ := hrad (R - 1) (by omega)
      obtain ⟨p1, p2⟩ := abs_le.mp e1
      obtain ⟨q1, q2⟩ := abs_le.mp b1
      rw [abs_le]
      constructor <;> linarith
    · refine ⟨C + 60, ?_⟩
      filter_upwards [eventually_ge_atTop (NM + NR + 2)] with R hR
      show |((R - 1 : ℕ) : ℝ) / 4 + 5 * weightedRadius 1 (R - 1) ^ 2 / 48 -
        weightedRadius 1 (R - 1) / 8 -
          (classOrderLogMean (2 * R + 1) - Real.logb 2 3 - R / 2)| ≤ C + 60
      have hm := hmean (2 * R + 1) (by omega) (odd_two_mul_add_one R)
      have hq := rpow_neg_quarter_le_one (by omega : 0 < 2 * R + 1)
      rw [sqrt_div_six, quarter_three_halves] at hm
      obtain ⟨e1, e2⟩ := classEta_odd_bounds R (by omega)
      obtain ⟨b1, b2⟩ := hrad (R - 1) (by omega)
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
      rw [classOrderLogMean_eq, hcast1, abs_le]
      constructor <;> linarith
  have hu : Tendsto (fun R ↦ t / classOrderLogScale (2 * R + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (classOrderLogScale_tendsto h2R)
  have hD : Tendsto (fun R ↦ dimensionCharFun R (t / classOrderLogScale (2 * R + 1))) atTop
      (𝓝 1) :=
    dimensionCharFun_tendsto_one hu _
  have hY := hmain.mul hD
  rw [mul_one] at hY
  have hmix : Tendsto (fun R ↦
      oddClassOrderModelMeanC R (orderCharWeight t (classOrderLogMean (2 * R + 1))
          (classOrderLogScale (2 * R + 1))) -
        Complex.exp (((-(t / classOrderLogScale (2 * R + 1) *
          (classOrderLogMean (2 * R + 1) - Real.logb 2 3 - R / 2)) : ℝ) : ℂ) * Complex.I) *
          classKernelRankCharFun (R - 1) (t / classOrderLogScale (2 * R + 1)) *
            dimensionCharFun R (t / classOrderLogScale (2 * R + 1))) atTop (𝓝 0) := by
    have hb : Tendsto (fun R ↦ 16 / weightedScale 1 R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (weightedScale_tendsto_atTop 1)
    apply squeeze_zero_norm' _ hb
    filter_upwards [eventually_ge_atTop (NC + 1)] with R hR
    have hc0 := classCoefficient_pos R
    have hd0 := classCoefficient_pos (R - 1)
    have hl0 : 0 ≤ classCoefficient R / (classCoefficient R + classCoefficient (R - 1)) :=
      div_nonneg hc0.le (by linarith)
    rw [oddClassOrderModelMeanC_orderCharWeight, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hl0]
    have hX := norm_classCharProduct_le_one R R
      (-(t / classOrderLogScale (2 * R + 1) * (classOrderLogMean (2 * R + 1) - 0 - R / 2)))
      (t / classOrderLogScale (2 * R + 1))
    have hY' := norm_classCharProduct_le_one (R - 1) R
      (-(t / classOrderLogScale (2 * R + 1) *
        (classOrderLogMean (2 * R + 1) - Real.logb 2 3 - R / 2)))
      (t / classOrderLogScale (2 * R + 1))
    have hXY := (norm_sub_le _ _).trans (add_le_add hX hY')
    have h1 : classCoefficient R / (classCoefficient R + classCoefficient (R - 1)) ≤
        classCoefficient R / classCoefficient (R - 1) :=
      div_le_div_of_nonneg_left hc0.le hd0 (by linarith)
    have h3 := hratio R (by omega)
    have hL0 : 0 ≤ 8 / weightedScale 1 R := div_nonneg (by norm_num) (weightedScale_nonneg 1 R)
    calc _ ≤ 8 / weightedScale 1 R * (1 + 1) := mul_le_mul (h1.trans h3) hXY (norm_nonneg _) hL0
      _ = 16 / weightedScale 1 R := by ring
  have herr : Tendsto (fun R ↦ charFun (classOrderLogLaw (2 * R + 1)) t -
      oddClassOrderModelMeanC R (orderCharWeight t (classOrderLogMean (2 * R + 1))
        (classOrderLogScale (2 * R + 1)))) atTop (𝓝 0) := by
    have hb := (tendsto_two_rpow_neg hc).const_mul (2 * K)
    rw [mul_zero] at hb
    apply squeeze_zero_norm' _ hb
    filter_upwards [eventually_ge_atTop N] with R hR
    rw [classOrderLogLaw_charFun]
    exact htr R hR _ fun M ↦ (norm_orderCharWeight _ _ _ M).le
  have hsum := (hY.add hmix).add herr
  rw [add_zero, add_zero] at hsum
  apply hsum.congr'
  filter_upwards with R
  ring

/-- If the class form of T1 holds, then `classOrderLogLaw n` converges weakly to the standard
normal distribution. -/
theorem tendsto_classOrderLogLaw_of_classT1 (hT : ClassT1) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n ↦ ⟨classOrderLogLaw n, inferInstance⟩) atTop
      (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  show Tendsto (fun n ↦ charFun (classOrderLogLaw n) t) atTop
    (𝓝 (charFun (gaussianReal 0 1) t))
  rw [charFun_gaussianReal_zero_one]
  exact tendsto_of_even_odd (classOrderLogCharFun_even_tendsto hT t)
    (classOrderLogCharFun_odd_tendsto hT t)

/-- **The class limit law.** If the class form of T1 holds, then
`(log₂ |G| - E[log₂ |G|]) / (49n/384)^{1/4}`, for a uniform random conjugacy class of subgroups
`G` of `S_n`, converges in distribution to a standard normal variable. -/
theorem classOrderLogLimitLaw_of_classT1 (hT : ClassT1) :
    ∃ μ : ℕ → ProbabilityMeasure ℝ,
      (∀ n : ℕ, (μ n : Measure ℝ) = (subgroupClassCount n : ℝ≥0∞)⁻¹ •
        Measure.sum (fun q : SubgroupConjClasses (Fin n) ↦
          Measure.dirac ((Real.logb 2 (Nat.card q.out) -
              (∑ᶠ q' : SubgroupConjClasses (Fin n), Real.logb 2 (Nat.card q'.out)) /
                subgroupClassCount n) / (49 * (n : ℝ) / 384) ^ (1 / 4 : ℝ)))) ∧
      Tendsto μ atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) :=
  ⟨fun n ↦ ⟨classOrderLogLaw n, inferInstance⟩, fun _ ↦ rfl,
    tendsto_classOrderLogLaw_of_classT1 hT⟩

end SymmetricSubgroupAsymptotics
