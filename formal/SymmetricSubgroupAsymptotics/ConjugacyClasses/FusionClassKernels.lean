module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.FusionClassSums
public import SymmetricSubgroupAsymptotics.OrderMoments.FusionOrderKernels
public import SymmetricSubgroupAsymptotics.OrderMoments.FusionOrderUnion

@[expose] public section

/-!
# The fusion kernels against the class benchmark

The class forms of the cold, hot, and direct fusion kernels. The class pointing ratio
`B̃_s(b) / B̃_s(b+2h)` has the bound of the weighted pointing ratio (`classPointingRatio_le`),
so every cold and direct kernel decays at the same rate. The hot kernels use the order moments:
`|N(J)| ≤ b!` turns the class moment of `Φ^q` into its order moment, the class benchmark is at
least `exactBenchmark n / n!` (`exactBenchmark_le_classBenchmark`), and the extra factorial is
absorbed by the coarse estimate (`fusionCoarseEstimate_factorial_mul`). The direct kernels need
the first class moment, with the factor `(b+v)!/b!` of `classSourceMoment_le`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators

namespace SymmetricSubgroupAsymptotics

open OrderMoments

/-! ### The class benchmark dominates the unweighted one -/

theorem weightedCriticalCoefficient_zero_le_class (s r : ℕ) :
    weightedCriticalCoefficient 0 r ≤ classCriticalCoefficient s r := by
  unfold weightedCriticalCoefficient classCriticalCoefficient
  have h1 : (1 : ℚ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  apply quarticCoefficient_mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simp only [pow_zero]; linarith
  · simp only [pow_zero]; linarith

theorem weightedParityCoefficient_zero_le_class (s ε r : ℕ) :
    weightedParityCoefficient 0 ε r ≤ classParityCoefficient s ε r := by
  unfold weightedParityCoefficient classParityCoefficient
  apply add_le_add (weightedCriticalCoefficient_zero_le_class s r)
  split_ifs
  · have h := weightedCriticalCoefficient_zero_le_class s (r - 1)
    have hc := weightedCriticalCoefficient_nonneg 0 (r - 1)
    have h3 : (1 : ℚ) ≤ 3 ^ s := one_le_pow₀ (by norm_num)
    have hC := classCriticalCoefficient_nonneg s (r - 1)
    simp only [pow_zero, one_mul]
    nlinarith
  · exact le_rfl

/-- `n! B̃_s(n)` is at least the unweighted benchmark. -/
theorem exactBenchmark_le_classBenchmark (s n : ℕ) :
    exactBenchmark n ≤ (n.factorial : ℝ) * classBenchmark s n := by
  rw [← weightedBenchmark_zero]
  unfold weightedBenchmark classBenchmark
  have hG : (weightedGaussianSum 0 (halfDegree n) : ℝ) ≤ weightedGaussianSum s (halfDegree n) := by
    rw [weightedGaussianSum_zero]
    exact_mod_cast binaryGaussianSum_le_weighted s _
  have hP : (weightedParityCoefficient 0 (parity n) (halfDegree n) : ℝ) ≤
      classParityCoefficient s (parity n) (halfDegree n) := by
    exact_mod_cast weightedParityCoefficient_zero_le_class s _ _
  have hP0 : (0 : ℝ) < weightedParityCoefficient 0 (parity n) (halfDegree n) := by
    exact_mod_cast weightedParityCoefficient_pos 0 _ _
  have hGs : (0 : ℝ) < weightedGaussianSum s (halfDegree n) := by
    exact_mod_cast weightedGaussianSum_pos s _
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hG hf.le) hP hP0.le (mul_pos hf hGs).le

theorem inv_classBenchmark_le (s n : ℕ) :
    1 / classBenchmark s n ≤ (n.factorial : ℝ) / exactBenchmark n := by
  rw [div_le_div_iff₀ (classBenchmark_pos s n) (exactBenchmark_pos n), one_mul]
  exact exactBenchmark_le_classBenchmark s n

/-! ### The class pointing ratio -/

theorem classParityCoefficient_shift_le (s ε k h : ℕ) :
    classParityCoefficient s ε k ≤
      ((k + h : ℕ) : ℚ) ^ h * classParityCoefficient s ε (k + h) := by
  unfold classParityCoefficient
  rw [mul_add]
  apply add_le_add (classCriticalCoefficient_shift_le s k h)
  split_ifs with h1 h2 h2
  · have hshift := classCriticalCoefficient_shift_le s (k - 1) h
    have hk : k - 1 + h = k + h - 1 := by omega
    rw [hk] at hshift
    have hmono : ((k + h - 1 : ℕ) : ℚ) ^ h ≤ ((k + h : ℕ) : ℚ) ^ h := by
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast (by omega)
    have hc := classCriticalCoefficient_nonneg s (k + h - 1)
    calc
      3 ^ s * classCriticalCoefficient s (k - 1) ≤
          3 ^ s * (((k + h - 1 : ℕ) : ℚ) ^ h * classCriticalCoefficient s (k + h - 1)) :=
        mul_le_mul_of_nonneg_left hshift (by positivity)
      _ ≤ 3 ^ s * (((k + h : ℕ) : ℚ) ^ h * classCriticalCoefficient s (k + h - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmono hc) (by positivity)
      _ = _ := by ring
  · exfalso
    exact h2 ⟨h1.1, by omega⟩
  · exact mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (classCriticalCoefficient_nonneg _ _))
  · simp

/-- The class pointing ratio `B̃_s(b) / B̃_s(b+2h)`. -/
def classPointingRatio (s b h : ℕ) : ℝ :=
  classBenchmark s b / classBenchmark s (b + 2 * h)

theorem classPointingRatio_nonneg (s b h : ℕ) : 0 ≤ classPointingRatio s b h := by
  unfold classPointingRatio
  have hb := classBenchmark_pos s b
  have hn := classBenchmark_pos s (b + 2 * h)
  positivity

theorem classPointingRatio_eq (s b h : ℕ) :
    classPointingRatio s b h =
      ((weightedGaussianSum s (halfDegree b) : ℝ) / weightedGaussianSum s (halfDegree b + h)) *
      ((classParityCoefficient s (parity b) (halfDegree b) : ℝ) /
        classParityCoefficient s (parity b) (halfDegree b + h)) := by
  have hr : halfDegree (b + 2 * h) = halfDegree b + h := by unfold halfDegree; omega
  have hp : parity (b + 2 * h) = parity b := by unfold parity; omega
  unfold classPointingRatio classBenchmark
  rw [hr, hp, mul_div_mul_comm]

/-- The class pointing ratio has the bound of the weighted one (`weightedPointingRatio_le`). -/
theorem classPointingRatio_le (s b h : ℕ) :
    classPointingRatio s b h ≤
      (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * ((eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (((h : ℝ) + 1) / 4)) *
        (((b + 2 * h + 1 : ℕ) : ℝ) ^ (h + 1)) *
          (2 : ℝ) ^ (-(h : ℝ) * b / 4 - (h : ℝ) ^ 2 / 4)) := by
  rw [classPointingRatio_eq]
  have hφ := euler_positive
  have hk' : b ≤ 2 * halfDegree b + 1 := by unfold halfDegree; omega
  have hcoeff : (classParityCoefficient s (parity b) (halfDegree b) : ℝ) /
      classParityCoefficient s (parity b) (halfDegree b + h) ≤
        (((halfDegree b + h : ℕ) : ℝ)) ^ h := by
    have hp : 0 < (classParityCoefficient s (parity b) (halfDegree b + h) : ℝ) := by
      exact_mod_cast classParityCoefficient_pos s _ _
    apply (div_le_iff₀ hp).mpr
    exact_mod_cast classParityCoefficient_shift_le s (parity b) (halfDegree b) h
  have hgauss : (weightedGaussianSum s (halfDegree b) : ℝ) /
      weightedGaussianSum s (halfDegree b + h) ≤
      eulerProduct⁻¹ ^ 2 * ((halfDegree b : ℝ) + 1) *
        (2 : ℝ) ^ (-(h : ℝ) * halfDegree b / 2 - (h : ℝ) ^ 2 / 4 + (s : ℝ) ^ 2 / 4 + 1 / 4) := by
    apply (weightedGaussianRatio_le s (halfDegree b) h).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (Nat.cast_nonneg (α := ℝ) h)]
  have hpoly : ((halfDegree b : ℝ) + 1) * (((halfDegree b + h : ℕ) : ℝ)) ^ h ≤
      ((b + 2 * h + 1 : ℕ) : ℝ) ^ (h + 1) := by
    rw [pow_succ']
    have ha : (halfDegree b : ℝ) + 1 ≤ ((b + 2 * h + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show halfDegree b + 1 ≤ b + 2 * h + 1 by unfold halfDegree; omega)
    have hb : ((halfDegree b + h : ℕ) : ℝ) ≤ ((b + 2 * h + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show halfDegree b + h ≤ b + 2 * h + 1 by unfold halfDegree; omega)
    exact mul_le_mul ha (pow_le_pow_left₀ (by positivity) hb h) (by positivity) (by positivity)
  have he : -(h : ℝ) * halfDegree b / 2 - (h : ℝ) ^ 2 / 4 + (s : ℝ) ^ 2 / 4 + 1 / 4 ≤
      (s : ℝ) ^ 2 / 4 + (((h : ℝ) + 1) / 4 + (-(h : ℝ) * b / 4 - (h : ℝ) ^ 2 / 4)) := by
    have hkR : (b : ℝ) ≤ 2 * (halfDegree b : ℝ) + 1 := by exact_mod_cast hk'
    nlinarith [mul_nonneg (show 0 ≤ (h : ℝ) by positivity) (sub_nonneg.mpr hkR)]
  calc
    _ ≤ (eulerProduct⁻¹ ^ 2 * ((halfDegree b : ℝ) + 1) *
        (2 : ℝ) ^ (-(h : ℝ) * halfDegree b / 2 - (h : ℝ) ^ 2 / 4 + (s : ℝ) ^ 2 / 4 + 1 / 4)) *
        (((halfDegree b + h : ℕ) : ℝ)) ^ h := by
      have h1 : (0 : ℝ) ≤ (classParityCoefficient s (parity b) (halfDegree b) : ℝ) /
          classParityCoefficient s (parity b) (halfDegree b + h) := by
        apply div_nonneg
        · exact_mod_cast (classParityCoefficient_pos s _ _).le
        · exact_mod_cast (classParityCoefficient_pos s _ _).le
      exact mul_le_mul hgauss hcoeff h1 (by positivity)
    _ = eulerProduct⁻¹ ^ 2 * (((halfDegree b : ℝ) + 1) *
        (((halfDegree b + h : ℕ) : ℝ)) ^ h) *
        (2 : ℝ) ^ (-(h : ℝ) * halfDegree b / 2 - (h : ℝ) ^ 2 / 4 + (s : ℝ) ^ 2 / 4 + 1 / 4) := by
      ring
    _ ≤ eulerProduct⁻¹ ^ 2 * (((b + 2 * h + 1 : ℕ) : ℝ) ^ (h + 1)) *
        (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4 + (((h : ℝ) + 1) / 4 + (-(h : ℝ) * b / 4 - (h : ℝ) ^ 2 / 4))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by positivity))
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) he) (by positivity) (by positivity)
    _ = _ := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring

/-! ### Cold kernels -/

/-- The class form of `weightedColdKernel`. No normalizer divides it. -/
def classColdKernel (s b h : ℕ) (D g : ℝ) : ℝ :=
  classPointingRatio s b h * D * (2 : ℝ) ^ (((h : ℝ) / 4 - g / 16) * b)

theorem classColdKernel_nonneg (s b h : ℕ) {D g : ℝ} (hD : 0 ≤ D) :
    0 ≤ classColdKernel s b h D g := by
  unfold classColdKernel
  have := classPointingRatio_nonneg s b h
  positivity

theorem classColdKernel_mul_left (s b h : ℕ) (c D g : ℝ) :
    classColdKernel s b h (c * D) g = c * classColdKernel s b h D g := by
  unfold classColdKernel
  ring

theorem classColdKernel_le (s b h : ℕ) {D g : ℝ} (hD : 0 ≤ D) :
    classColdKernel s b h D g ≤
      ((2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (((h : ℝ) + 1) / 4) * D) *
        ((b + 2 * h + 1 : ℕ) : ℝ) ^ (h + 1) * (2 : ℝ) ^ (-(g / 16) * b) := by
  have hφ := euler_positive
  unfold classColdKernel
  calc
    _ ≤ (((2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * ((eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (((h : ℝ) + 1) / 4)) *
        ((b + 2 * h + 1 : ℕ) : ℝ) ^ (h + 1) * (2 : ℝ) ^ (-(h : ℝ) * b / 4 - (h : ℝ) ^ 2 / 4))) *
        D) * (2 : ℝ) ^ (((h : ℝ) / 4 - g / 16) * b) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (classPointingRatio_le s b h) hD) (by positivity)
    _ = ((2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (((h : ℝ) + 1) / 4) *
        D) * ((b + 2 * h + 1 : ℕ) : ℝ) ^ (h + 1) *
          (2 : ℝ) ^ (-(h : ℝ) ^ 2 / 4 - (g / 16) * b) := by
      have he : -(h : ℝ) ^ 2 / 4 - (g / 16) * b =
          (-(h : ℝ) * b / 4 - (h : ℝ) ^ 2 / 4) + (((h : ℝ) / 4 - g / 16) * b) := by ring
      rw [he, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [sq_nonneg (h : ℝ)]))
      (by positivity)

theorem classColdKernel_eventually (s h : ℕ) {D g : ℝ} (hD : 0 ≤ D) (hg : 0 < g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℕ in atTop,
      classColdKernel s b h D g ≤ C * (2 : ℝ) ^ (-(g / 32) * b) := by
  let A : ℝ := (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * eulerProduct⁻¹ ^ 2 *
    (2 : ℝ) ^ (((h : ℝ) + 1) / 4) * D
  have hφ := euler_positive
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A * ((2 * h + 2 : ℕ) : ℝ) ^ (h + 1) + 1, by positivity, ?_⟩
  filter_upwards [eventually_shifted_natpow_mul_exponential_le (2 * h + 1) (h + 1)
    (show 0 < g / 16 by positivity)] with b hb
  have hshift : b + (2 * h + 1) = b + 2 * h + 1 := by omega
  rw [hshift] at hb
  have hr : (g / 16) / 2 = g / 32 := by ring
  rw [hr] at hb
  calc
    _ ≤ A * (((b + 2 * h + 1 : ℕ) : ℝ) ^ (h + 1) * (2 : ℝ) ^ (-(g / 16) * b)) := by
      simpa [A, mul_assoc] using classColdKernel_le s b h (g := g) hD
    _ ≤ A * (((2 * h + 2 : ℕ) : ℝ) ^ (h + 1) * (2 : ℝ) ^ (-(g / 32) * b)) :=
      mul_le_mul_of_nonneg_left hb hA
    _ ≤ _ := by nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(g / 32) * b)]

theorem classColdKernel_finite_sum (s : ℕ) {ι : Type*} [Fintype ι]
    (h : ι → ℕ) (D g : ι → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hD : ∀ i, 0 ≤ D i) (hg : ∀ i, γ ≤ g i) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℕ in atTop,
      (∑ i, classColdKernel s b (h i) (D i) (g i)) ≤ C * (2 : ℝ) ^ (-(γ / 32) * b) := by
  choose C hC hbound using fun i ↦ classColdKernel_eventually s (h i) (hD i)
    (hγ.trans_le (hg i))
  have hs : 0 ≤ ∑ i, C i := Finset.sum_nonneg (fun i _ ↦ (hC i).le)
  refine ⟨(∑ i, C i) + 1, by positivity, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hbound] with b hb
  calc
    _ ≤ ∑ i, C i * (2 : ℝ) ^ (-(γ / 32) * b) := by
      apply Finset.sum_le_sum
      intro i _
      apply (hb i).trans
      apply mul_le_mul_of_nonneg_left _ (hC i).le
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith [mul_nonneg (sub_nonneg.mpr (hg i)) (show 0 ≤ (b : ℝ) by positivity)]
    _ = (∑ i, C i) * (2 : ℝ) ^ (-(γ / 32) * b) := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem classColdKernel_shifted_finite_sum (s : ℕ) {ι : Type*} [Fintype ι]
    (h : ι → ℕ) (D g : ι → ℝ) (hD : ∀ i, 0 ≤ D i) (hg : ∀ i, 0 < g i) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ i, classColdKernel s (n - 2 * h i) (h i) (D i) (g i) ≤
        C * (2 : ℝ) ^ (-κ * (n : ℝ)) := by
  have hdecay := fusion_finite_shifted_decay
    (fun i b => classColdKernel s b (h i) (D i) (g i)) (fun i => 2 * h i) 1 (fun i => ?_)
  · simpa only [pow_one] using hdecay
  · obtain ⟨C, hC, hbound⟩ := classColdKernel_eventually s (h i) (hD i) (hg i)
    exact ⟨C, g i / 32, hC, div_pos (hg i) (by norm_num),
      by simpa only [pow_one] using hbound⟩

/-- The cold part of the class finite menu, normalized. -/
theorem classKernel_cold_identity (s b h v : ℕ) (D e x : ℝ) :
    x * fusionLocalFactor b h v D e * fusionLocalThreshold b v e /
        classBenchmark s (b + 2 * h) =
      classColdKernel s b h D (16 * e) * (x / classBenchmark s b) := by
  have hb := ne_of_gt (classBenchmark_pos s b)
  have hn := ne_of_gt (classBenchmark_pos s (b + 2 * h))
  unfold fusionLocalFactor fusionLocalThreshold classColdKernel classPointingRatio
  have he : ((((2 * h : ℕ) : ℝ) - (v : ℝ) - 16 * e) / 8 * (b : ℝ)) +
      (((v : ℝ) / 8 + e) * (b : ℝ)) = (((h : ℝ) / 4 - (16 * e) / 16) * (b : ℝ)) := by
    push_cast
    ring
  rw [← he, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  field_simp

/-! ### Hot kernels -/

/-- A factorial does not change the coarse exponent. -/
theorem fusionCoarseEstimate_factorial_mul (f : ℕ → ℝ) (hf : FusionCoarseEstimate f) :
    FusionCoarseEstimate (fun n ↦ (n.factorial : ℝ) * f n) := by
  intro ε hε
  filter_upwards [hf (ε / 2) (by positivity),
    eventually_exponential_le_inv_rpow (show 0 < ε / 2 by positivity) (1 : ℝ),
    eventually_ge_atTop 1] with n hn hpow hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hns : (n : ℝ) ≤ (2 : ℝ) ^ (ε / 2 * (n : ℝ)) := by
    rw [Real.rpow_one, le_div_iff₀ hnpos] at hpow
    have h2 : (2 : ℝ) ^ (ε / 2 * (n : ℝ)) * (2 : ℝ) ^ (-(ε / 2) * (n : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num)]
      simp
    have hp := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (ε / 2 * (n : ℝ))
    calc
      (n : ℝ) = ((2 : ℝ) ^ (ε / 2 * (n : ℝ)) * (2 : ℝ) ^ (-(ε / 2) * (n : ℝ))) * n := by
        rw [h2, one_mul]
      _ = (2 : ℝ) ^ (ε / 2 * (n : ℝ)) * ((2 : ℝ) ^ (-(ε / 2) * (n : ℝ)) * n) := by ring
      _ ≤ (2 : ℝ) ^ (ε / 2 * (n : ℝ)) * 1 := mul_le_mul_of_nonneg_left hpow hp.le
      _ = _ := mul_one _
  have hfact : (n.factorial : ℝ) ≤ (2 : ℝ) ^ (ε / 2 * (n : ℝ) ^ 2) := by
    have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    calc
      (n.factorial : ℝ) ≤ (n : ℝ) ^ n := h1
      _ ≤ ((2 : ℝ) ^ (ε / 2 * (n : ℝ))) ^ n := pow_le_pow_left₀ (by positivity) hns n
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1
        ring
  by_cases hf0 : f n ≤ 0
  · have hF : (0 : ℝ) ≤ n.factorial := by positivity
    have hp := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((1 / 16 + ε) * (n : ℝ) ^ 2)
    nlinarith
  · calc
      (n.factorial : ℝ) * f n ≤
          (2 : ℝ) ^ (ε / 2 * (n : ℝ) ^ 2) * (2 : ℝ) ^ ((1 / 16 + ε / 2) * (n : ℝ) ^ 2) :=
        mul_le_mul hfact hn (le_of_lt (not_le.mp hf0)) (by positivity)
      _ = _ := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        ring

/-- The order moment times the factorial of the degree. -/
def factorialOrderMoment (s n : ℕ) : ℝ := (n.factorial : ℝ) * orderMoment s n

theorem fusionCoarseEstimate_factorialOrderMoment (s : ℕ)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    FusionCoarseEstimate (factorialOrderMoment s) :=
  fusionCoarseEstimate_factorial_mul _ (fusionCoarseEstimate_orderMoment s hcoarse)

/-- The hot part of the class finite menu, normalized, with the order moment of `Φ^q`. -/
theorem classKernel_hot_le (s b h v : ℕ) {D e : ℝ} (hD : 0 ≤ D) :
    fusionLocalFactor b h v D e / (fusionLocalThreshold b v e) ^ (fusionMoment e v b - 1) *
        orderMoment s (b + fusionMoment e v b * v) / classBenchmark s (b + 2 * h) ≤
      fusionHotKernel (factorialOrderMoment s) b h v D 1 e := by
  rw [← fusionKernel_hot_identity]
  unfold factorialOrderMoment fusionNormalizedPointing
  set M := fusionMoment e v b
  set X := fusionLocalFactor b h v D e / (fusionLocalThreshold b v e) ^ (M - 1)
  have hX : 0 ≤ X := by
    have := fusionLocalThreshold_pos b v e
    dsimp [X]
    unfold fusionLocalFactor
    positivity
  have hom : 0 ≤ orderMoment s (b + M * v) := by
    rw [orderMoment_eq_fintype_sum]
    positivity
  have hcB := classBenchmark_pos s (b + 2 * h)
  have heB := exactBenchmark_pos (b + 2 * h)
  have h1 := inv_classBenchmark_le s (b + 2 * h)
  have hfact : (b.factorial : ℝ) ≤ ((b + M * v).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hbf : (0 : ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  calc
    X * orderMoment s (b + M * v) / classBenchmark s (b + 2 * h) =
        (X * orderMoment s (b + M * v)) * (1 / classBenchmark s (b + 2 * h)) := by ring
    _ ≤ (X * orderMoment s (b + M * v)) *
        (((b + 2 * h).factorial : ℝ) / exactBenchmark (b + 2 * h)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((b + 2 * h).factorial : ℝ) / ((b.factorial : ℝ) * 1) / exactBenchmark (b + 2 * h) *
        (X * ((b.factorial : ℝ) * orderMoment s (b + M * v))) := by
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfact hom) hX

theorem classHotKernel_eventually (s : ℕ)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (h v : ℕ) (hv : 0 < v) {D e : ℝ} (hD : 0 ≤ D) (he : 0 < e) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ b : ℕ in atTop,
      fusionHotKernel (factorialOrderMoment s) b h v D 1 e ≤ C * (2 : ℝ) ^ (-κ * (b : ℝ) ^ 2) :=
  fusionHotKernel_eventually _ (fusionCoarseEstimate_factorialOrderMoment s hcoarse) h v hv hD
    one_pos he

/-! ### Direct kernels -/

/-- The class form of `weightedDirectKernel`. -/
def classDirectKernel (s b h v : ℕ) (D e : ℝ) : ℝ :=
  ((b + v).factorial : ℝ) / (b.factorial : ℝ) * fusionLocalFactor b h v D e *
    classBenchmark s (b + v) / classBenchmark s (b + 2 * h)

theorem classDirectKernel_nonneg (s b h v : ℕ) {D e : ℝ} (hD : 0 ≤ D) :
    0 ≤ classDirectKernel s b h v D e := by
  have hb := classBenchmark_pos s (b + v)
  have hn := classBenchmark_pos s (b + 2 * h)
  unfold classDirectKernel fusionLocalFactor
  positivity

theorem classDirectKernel_mul_left (s b h v : ℕ) (c D e : ℝ) :
    classDirectKernel s b h v (c * D) e = c * classDirectKernel s b h v D e := by
  unfold classDirectKernel fusionLocalFactor
  ring

/-- The direct part, normalized: a first class moment at degree `b + v`. -/
theorem classDirectKernel_identity (s b h v : ℕ) (D e x : ℝ) :
    fusionLocalFactor b h v D e * (((b + v).factorial : ℝ) / (b.factorial : ℝ) * x) /
        classBenchmark s (b + 2 * h) =
      classDirectKernel s b h v D e * (x / classBenchmark s (b + v)) := by
  have hb := ne_of_gt (classBenchmark_pos s (b + v))
  have hn := ne_of_gt (classBenchmark_pos s (b + 2 * h))
  unfold classDirectKernel
  field_simp

theorem classDirectKernel_cold_identity (s b h r : ℕ) (hr : r ≤ h) (D e : ℝ) :
    classDirectKernel s b h (2 * r) D e =
      (((b + 2 * r).factorial : ℝ) / (b.factorial : ℝ)) *
        (2 : ℝ) ^ (-(((h - r : ℕ) : ℝ) / 4 - 2 * e) * ((2 * r : ℕ) : ℝ)) *
          classColdKernel s (b + 2 * r) (h - r) D (32 * e) := by
  have hn : b + 2 * r + 2 * (h - r) = b + 2 * h := by omega
  have he : ((((2 * h : ℕ) : ℝ) - ((2 * r : ℕ) : ℝ) - 16 * e) / 8 * (b : ℝ)) =
      -(((h - r : ℕ) : ℝ) / 4 - 2 * e) * ((2 * r : ℕ) : ℝ) +
        (((h - r : ℕ) : ℝ) / 4 - (32 * e) / 16) * ((b + 2 * r : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hr]
    ring
  unfold classDirectKernel fusionLocalFactor classColdKernel classPointingRatio
  rw [hn, he, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have h1 := ne_of_gt (classBenchmark_pos s (b + 2 * h))
  have h2 := ne_of_gt (classBenchmark_pos s (b + 2 * r))
  field_simp

theorem classDirectKernel_eventually (s h r : ℕ) (hr : r ≤ h)
    {D e : ℝ} (hD : 0 ≤ D) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℕ in atTop,
      classDirectKernel s b h (2 * r) D e ≤ C * (2 : ℝ) ^ (-(e / 2) * (b : ℝ)) := by
  let A : ℝ := (2 : ℝ) ^ (-(((h - r : ℕ) : ℝ) / 4 - 2 * e) * ((2 * r : ℕ) : ℝ))
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨C, hC, hcold⟩ := classColdKernel_eventually s (h - r) hD
    (show 0 < 32 * e by positivity)
  have hrate : (32 * e) / 32 = e := by ring
  rw [hrate] at hcold
  have hshift := (tendsto_add_atTop_nat (2 * r)).eventually hcold
  refine ⟨A * C * ((2 * r + 1 : ℕ) : ℝ) ^ (2 * r) + 1, by positivity, ?_⟩
  filter_upwards [hshift,
    eventually_shifted_natpow_mul_exponential_le (2 * r) (2 * r) he] with b hb hpoly
  have hshiftExp : (2 : ℝ) ^ (-e * ((b + 2 * r : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-e * (b : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  calc
    _ = (((b + 2 * r).factorial : ℝ) / (b.factorial : ℝ)) * A *
        classColdKernel s (b + 2 * r) (h - r) D (32 * e) :=
      classDirectKernel_cold_identity s b h r hr D e
    _ ≤ (((b + 2 * r : ℕ) : ℝ) ^ (2 * r)) * A *
        (C * (2 : ℝ) ^ (-e * ((b + 2 * r : ℕ) : ℝ))) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (fusion_factorial_ratio_le b (2 * r)) hA.le
      · exact hb
      · exact classColdKernel_nonneg _ _ _ hD
      · positivity
    _ ≤ (((b + 2 * r : ℕ) : ℝ) ^ (2 * r)) * A * (C * (2 : ℝ) ^ (-e * (b : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hshiftExp hC.le) (by positivity)
    _ = A * C * (((b + 2 * r : ℕ) : ℝ) ^ (2 * r) * (2 : ℝ) ^ (-e * (b : ℝ))) := by ring
    _ ≤ A * C * (((2 * r + 1 : ℕ) : ℝ) ^ (2 * r) * (2 : ℝ) ^ (-(e / 2) * (b : ℝ))) :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ ≤ _ := by
      have hp := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(e / 2) * (b : ℝ))
      nlinarith

theorem classDirectKernel_shifted_finite_sum (s : ℕ) {ι : Type*} [Fintype ι]
    (h r : ι → ℕ) (D e : ι → ℝ) (hr : ∀ i, r i ≤ h i)
    (hD : ∀ i, 0 ≤ D i) (he : ∀ i, 0 < e i) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ i, classDirectKernel s (n - 2 * h i) (h i) (2 * r i) (D i) (e i) ≤
        C * (2 : ℝ) ^ (-κ * (n : ℝ)) := by
  have hdecay := fusion_finite_shifted_decay
    (fun i b => classDirectKernel s b (h i) (2 * r i) (D i) (e i))
    (fun i => 2 * h i) 1 (fun i => ?_)
  · simpa only [pow_one] using hdecay
  · obtain ⟨C, hC, hbound⟩ := classDirectKernel_eventually s (h i) (r i) (hr i) (hD i) (he i)
    exact ⟨C, e i / 2, hC, div_pos (he i) (by norm_num),
      by simpa only [pow_one] using hbound⟩

/-! ### Relabelling the points -/

/-- Relabelling the points does not change class terms. -/
theorem familyClassSum_relabel (s : ℕ) {X Y : Type*} [Finite X] [Finite Y] (e : X ≃ Y)
    (F : Set (Subgroup (Equiv.Perm X))) :
    familyClassSum s (FusionRelabelledFamily e F) = familyClassSum s F := by
  haveI := finite_subgroup_perm (X := X)
  haveI := finite_subgroup_perm (X := Y)
  let f : F → FusionRelabelledFamily e F := fun H => ⟨relabelSubgroup e H.1, H, rfl⟩
  have hinj : Function.Injective f := fun x y h =>
    Subtype.ext ((relabelSubgroup e).injective (congrArg Subtype.val h))
  have hsurj : Function.Surjective f := by
    rintro ⟨K, H, rfl⟩
    exact ⟨H, rfl⟩
  have hterm : ∀ H : F, classTerm s (f H).1 = classTerm s H.1 := fun H ↦
    classTerm_relabel s e H.1
  unfold familyClassSum
  apply le_antisymm
  · exact finsum_le_of_surjective hsurj (fun _ => classTerm_nonneg _ _) (fun H => (hterm H).le)
  · exact finsum_le_of_injective hinj (fun _ => classTerm_nonneg _ _) (fun H => (hterm H).ge)

theorem familyClassSum_canonical (s : ℕ) {h n : ℕ} (U : Subgroup (Equiv.Perm (Fin (2 * h))))
    (hn : 2 * h ≤ n) (P : Subgroup (U × Equiv.Perm (Fin (n - 2 * h))) → Prop) :
    familyClassSum s (FusionCanonicalFamily U hn P) =
      familyClassSum s (FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P)) :=
  familyClassSum_relabel s _ _

/-! ### The class sums of the Fusion families against the kernels -/

/-- The class finite menu in the kernels: hot parts by the order moments of `Φ^q`, cold parts by
the class moment at degree `b`. -/
theorem fusionPhysical_menu_classRatio {h : ℕ} (U : Subgroup (Equiv.Perm (Fin (2 * h))))
    (b : ℕ) (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop) (hP : FusionOrbitNatural U P)
    (s : ℕ) (v : {N : Subgroup U // N.Normal} → ℕ) (D e : {N : Subgroup U // N.Normal} → ℝ)
    (Φ : {N : Subgroup U // N.Normal} → Subgroup (Equiv.Perm (Fin b)) → ℝ)
    (hD : ∀ N, 0 ≤ D N) (hΦ : ∀ N J, 0 ≤ Φ N J)
    (henvelope : ∀ N J, fusionClassSurvivingCount U P hP N J ≤
      fusionLocalFactor b h (v N) (D N) (e N) * Φ N J)
    (hmoment : ∀ N, (∑ᶠ J : Subgroup (Equiv.Perm (Fin b)),
      (Nat.card J : ℝ) ^ s * Φ N J ^ fusionMoment (e N) (v N) b) ≤
        orderMoment s (b + fusionMoment (e N) (v N) b * v N)) :
    familyClassSum s (FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P)) /
        classBenchmark s (b + 2 * h) ≤
      (Nat.card U : ℝ) ^ s * ∑ᶠ N : {N : Subgroup U // N.Normal},
        (fusionHotKernel (factorialOrderMoment s) b h (v N) (D N) 1 (e N) +
          classColdKernel s b h (D N) (16 * e N) * classMomentRatio s b) := by
  haveI := finite_subgroup (G := U)
  have hmenu := fusionPhysical_finite_menu_classSum U b P hP s Φ
    (fun N ↦ fusionLocalFactor b h (v N) (D N) (e N))
    (fun N ↦ fusionLocalThreshold b (v N) (e N))
    (fun N ↦ orderMoment s (b + fusionMoment (e N) (v N) b * v N))
    (fun N ↦ fusionMoment (e N) (v N) b)
    (fun N ↦ by
      have := hD N
      unfold fusionLocalFactor
      positivity)
    (fun N ↦ fusionLocalThreshold_pos b (v N) (e N)) hΦ henvelope
    (fun N ↦ fusionMoment_pos _ _ _)
    (fun N ↦ (sum_classTerm_le_sum s (fun J ↦ Φ N J ^ fusionMoment (e N) (v N) b)
      (fun J ↦ pow_nonneg (hΦ N J) _)).trans (hmoment N))
  have hcB := classBenchmark_pos s (b + 2 * h)
  refine (div_le_div_of_nonneg_right hmenu hcB.le).trans ?_
  rw [mul_div_assoc, div_eq_mul_inv, finsum_mul]
  refine mul_le_mul_of_nonneg_left (finsum_le_finsum_of_le fun N ↦ ?_) (by positivity)
  rw [← div_eq_mul_inv, add_div]
  apply add_le_add (classKernel_hot_le s b h (v N) (hD N))
  rw [classKernel_cold_identity]
  rfl

/-- The direct class bound: a first class moment at degree `b + v` with the factor
`(b+v)!/b!`. -/
theorem fusionPhysical_direct_classRatio {h : ℕ} (U : Subgroup (Equiv.Perm (Fin (2 * h))))
    (b : ℕ) (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop) (hP : FusionOrbitNatural U P)
    (s : ℕ) (v : {N : Subgroup U // N.Normal} → ℕ) (D e : {N : Subgroup U // N.Normal} → ℝ)
    (Φ : {N : Subgroup U // N.Normal} → Subgroup (Equiv.Perm (Fin b)) → ℝ)
    (hD : ∀ N, 0 ≤ D N)
    (henvelope : ∀ N J, fusionClassSurvivingCount U P hP N J ≤
      fusionLocalFactor b h (v N) (D N) (e N) * Φ N J)
    (hmoment : ∀ N, (∑ᶠ J : Subgroup (Equiv.Perm (Fin b)), classTerm s J * Φ N J) ≤
      ((b + v N).factorial : ℝ) / (b.factorial : ℝ) * classMoment s (b + v N)) :
    familyClassSum s (FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P)) /
        classBenchmark s (b + 2 * h) ≤
      (Nat.card U : ℝ) ^ s * ∑ᶠ N : {N : Subgroup U // N.Normal},
        classDirectKernel s b h (v N) (D N) (e N) * classMomentRatio s (b + v N) := by
  haveI := finite_subgroup (G := U)
  haveI := finite_subgroup_perm (X := Fin b)
  have hcB := classBenchmark_pos s (b + 2 * h)
  refine (div_le_div_of_nonneg_right (fusionOrbitFamily_classSum_le U P hP s) hcB.le).trans ?_
  rw [mul_div_assoc, div_eq_mul_inv, finsum_mul]
  refine mul_le_mul_of_nonneg_left (finsum_le_finsum_of_le fun N ↦ ?_) (by positivity)
  rw [← div_eq_mul_inv]
  have hL : 0 ≤ fusionLocalFactor b h (v N) (D N) (e N) := by
    have := hD N
    unfold fusionLocalFactor
    positivity
  have hsum : (∑ᶠ J : Subgroup (Equiv.Perm (Fin b)),
      classTerm s J * fusionClassSurvivingCount U P hP N J) ≤
      fusionLocalFactor b h (v N) (D N) (e N) *
        (((b + v N).factorial : ℝ) / (b.factorial : ℝ) * classMoment s (b + v N)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hmoment N) hL)
    rw [mul_finsum]
    refine finsum_le_finsum_of_le fun J ↦ ?_
    have := mul_le_mul_of_nonneg_left (henvelope N J) (classTerm_nonneg s J)
    linarith
  refine (div_le_div_of_nonneg_right hsum hcB.le).trans_eq ?_
  rw [classDirectKernel_identity]
  rfl

end SymmetricSubgroupAsymptotics

end
