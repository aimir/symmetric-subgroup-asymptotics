module

public import SymmetricSubgroupAsymptotics.OrderMoments.FusionOrderUnion
public import SymmetricSubgroupAsymptotics.Capacity.FusionPhysicalSummedSource
public import SymmetricSubgroupAsymptotics.Capacity.FusionCompleteSourceEnvelope
public import SymmetricSubgroupAsymptotics.GroupTheory.GrowingQuotientHotKernel

@[expose] public section

/-!
# Fusion of arbitrary width against the weighted benchmark

The weighted forms of the width kernels. Removing an orbit of width `w` changes the parity
of the degree when `w` is odd, so the parity coefficients are compared across parities
(`weightedParityCoefficient_cross_shift`), at the cost of a factor `3^s`. The weighted
pointing ratio is at most `2^{s²/4} 3^s` times the bound of the unweighted one
(`weightedWidthPointingRatio_le`).

The complete-quotient moment keeps its form with the weight `|J|^s`: the simultaneous
quotient graph projects onto its source `J`, so its order is at least `|J|`
(`completeQuotientWeight_orderMoment_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-! ### Parity coefficients across parities -/

theorem weightedParityCoefficient_upper (s ε k : ℕ) :
    weightedParityCoefficient s ε k ≤
      3 ^ s * ((k : ℚ) + 1) * weightedCriticalCoefficient s k := by
  unfold weightedParityCoefficient
  have h3 : (1 : ℚ) ≤ 3 ^ s := one_le_pow₀ (by norm_num)
  have hc := weightedCriticalCoefficient_nonneg s k
  have hk0 : (0 : ℚ) ≤ k := by positivity
  have h3k : 0 ≤ (3 : ℚ) ^ s * (k : ℚ) * weightedCriticalCoefficient s k := by positivity
  have h3c : weightedCriticalCoefficient s k ≤ 3 ^ s * weightedCriticalCoefficient s k :=
    le_mul_of_one_le_left hc h3
  split_ifs with hk
  · have hs := weightedCriticalCoefficient_shift_le s (k - 1) 1
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1, pow_one] at hs
    have h1 := mul_le_mul_of_nonneg_left hs (show (0 : ℚ) ≤ 3 ^ s by positivity)
    nlinarith
  · nlinarith

theorem weightedParityCoefficient_cross_shift (s ε δ k t : ℕ) :
    weightedParityCoefficient s ε k ≤
      3 ^ s * ((k : ℚ) + 1) * (2 * ((k + t : ℕ) : ℚ)) ^ t *
        weightedParityCoefficient s δ (k + t) := by
  have hs := weightedCriticalCoefficient_shift_le s k t
  calc
    _ ≤ 3 ^ s * ((k : ℚ) + 1) * weightedCriticalCoefficient s k :=
      weightedParityCoefficient_upper s ε k
    _ ≤ 3 ^ s * ((k : ℚ) + 1) * ((2 * ((k + t : ℕ) : ℚ)) ^ t *
        weightedCriticalCoefficient s (k + t)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (critical_le_weightedParity s δ (k + t))
        (by positivity)

/-! ### The weighted width pointing ratio -/

/-- The weighted form of `fusionWidthPointingRatio`. -/
def weightedWidthPointingRatio (s b w : ℕ) : ℝ :=
  ((b + w).factorial : ℝ) / (b.factorial : ℝ) * weightedBenchmark s b /
    weightedBenchmark s (b + w)

theorem weightedWidthPointingRatio_nonneg (s b w : ℕ) :
    0 ≤ weightedWidthPointingRatio s b w := by
  unfold weightedWidthPointingRatio
  have hb := weightedBenchmark_pos s b
  have hn := weightedBenchmark_pos s (b + w)
  positivity

theorem weightedWidthPointingRatio_eq (s b w : ℕ) :
    weightedWidthPointingRatio s b w =
      ((weightedGaussianSum s (halfDegree b) : ℝ) /
        weightedGaussianSum s (halfDegree (b + w))) *
      ((weightedParityCoefficient s (parity b) (halfDegree b) : ℝ) /
        weightedParityCoefficient s (parity (b + w)) (halfDegree (b + w))) := by
  unfold weightedWidthPointingRatio weightedBenchmark
  have hf : (b.factorial : ℝ) ≠ 0 := by positivity
  have hF : ((b + w).factorial : ℝ) ≠ 0 := by positivity
  have hG : (weightedGaussianSum s (halfDegree (b + w)) : ℝ) ≠ 0 := by
    exact_mod_cast (weightedGaussianSum_pos s _).ne'
  have hP : (weightedParityCoefficient s (parity (b + w)) (halfDegree (b + w)) : ℝ) ≠ 0 := by
    exact_mod_cast (weightedParityCoefficient_pos s _ _).ne'
  field_simp

/-- The weighted form of `fusionWidthPointingRatio_le`. -/
theorem weightedWidthPointingRatio_le (s b w : ℕ) :
    weightedWidthPointingRatio s b w ≤
      ((2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * 3 ^ s) *
        ((eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (((w : ℝ) + 1) / 4)) *
          ((b + w + 1 : ℕ) : ℝ) ^ (w + 2) * (2 : ℝ) ^ (-(halfDegree w : ℝ) * b / 4)) := by
  let k := halfDegree b
  let t := halfDegree (b + w) - k
  have hkt : k + t = halfDegree (b + w) := by dsimp [k, t, halfDegree]; omega
  have htw : t ≤ w := by dsimp [t, k, halfDegree]; omega
  have hht : halfDegree w ≤ t := by dsimp [t, k, halfDegree]; omega
  have hkb : b ≤ 2 * k + 1 := by dsimp [k, halfDegree]; omega
  have hkn : 2 * (k + t) ≤ b + w := by rw [hkt]; unfold halfDegree; omega
  have hφ := euler_positive
  have hcoefpos : 0 < (weightedParityCoefficient s (parity (b + w)) (k + t) : ℝ) := by
    exact_mod_cast weightedParityCoefficient_pos s (parity (b + w)) (k + t)
  have hcoef : (weightedParityCoefficient s (parity b) k : ℝ) /
      weightedParityCoefficient s (parity (b + w)) (k + t) ≤
      3 ^ s * ((k : ℝ) + 1) * (2 * ((k + t : ℕ) : ℝ)) ^ t := by
    apply (div_le_iff₀ hcoefpos).mpr
    exact_mod_cast weightedParityCoefficient_cross_shift s (parity b) (parity (b + w)) k t
  have hgauss : (weightedGaussianSum s k : ℝ) / weightedGaussianSum s (k + t) ≤
      eulerProduct⁻¹ ^ 2 * ((k : ℝ) + 1) *
        (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4 + (-(t : ℝ) * k / 2 - (t : ℝ) ^ 2 / 4 + 1 / 4)) := by
    apply (weightedGaussianRatio_le s k t).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (Nat.cast_nonneg (α := ℝ) t)]
  have hpoly : ((k : ℝ) + 1) ^ 2 * (2 * ((k + t : ℕ) : ℝ)) ^ t ≤
      ((b + w + 1 : ℕ) : ℝ) ^ (w + 2) := by
    have hk : (k : ℝ) + 1 ≤ ((b + w + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show k + 1 ≤ b + w + 1 by omega)
    have hn : 2 * ((k + t : ℕ) : ℝ) ≤ ((b + w + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * (k + t) ≤ b + w + 1 by omega)
    have h1 : (1 : ℝ) ≤ ((b + w + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ b + w + 1 by omega)
    calc
      _ ≤ ((b + w + 1 : ℕ) : ℝ) ^ 2 * ((b + w + 1 : ℕ) : ℝ) ^ t :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hk 2)
          (pow_le_pow_left₀ (by positivity) hn t) (by positivity) (by positivity)
      _ = ((b + w + 1 : ℕ) : ℝ) ^ (t + 2) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := pow_le_pow_right₀ h1 (by omega)
  have hexp : -(t : ℝ) * k / 2 - (t : ℝ) ^ 2 / 4 + 1 / 4 ≤
      ((w : ℝ) + 1) / 4 + (-(halfDegree w : ℝ) * b / 4) := by
    have hhtR : (halfDegree w : ℝ) ≤ (t : ℝ) := by exact_mod_cast hht
    have hhwR : (halfDegree w : ℝ) ≤ (w : ℝ) := by
      exact_mod_cast (show halfDegree w ≤ w by unfold halfDegree; omega)
    have hkbR : (b : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hkb
    nlinarith [sq_nonneg (t : ℝ),
      mul_nonneg (sub_nonneg.mpr hhtR) (show 0 ≤ (k : ℝ) by positivity),
      mul_nonneg (show 0 ≤ (halfDegree w : ℝ) by positivity) (sub_nonneg.mpr hkbR)]
  rw [weightedWidthPointingRatio_eq, ← hkt]
  change ((weightedGaussianSum s k : ℝ) / weightedGaussianSum s (k + t)) *
    ((weightedParityCoefficient s (parity b) k : ℝ) /
      weightedParityCoefficient s (parity (b + w)) (k + t)) ≤ _
  have hratio0 : (0 : ℝ) ≤ (weightedParityCoefficient s (parity b) k : ℝ) /
      weightedParityCoefficient s (parity (b + w)) (k + t) :=
    div_nonneg (by exact_mod_cast (weightedParityCoefficient_pos _ _ _).le) hcoefpos.le
  calc
    _ ≤ (eulerProduct⁻¹ ^ 2 * ((k : ℝ) + 1) *
          (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4 + (-(t : ℝ) * k / 2 - (t : ℝ) ^ 2 / 4 + 1 / 4))) *
        (3 ^ s * ((k : ℝ) + 1) * (2 * ((k + t : ℕ) : ℝ)) ^ t) :=
      mul_le_mul hgauss hcoef hratio0 (by positivity)
    _ = 3 ^ s * eulerProduct⁻¹ ^ 2 * (((k : ℝ) + 1) ^ 2 * (2 * ((k + t : ℕ) : ℝ)) ^ t) *
        (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4 + (-(t : ℝ) * k / 2 - (t : ℝ) ^ 2 / 4 + 1 / 4)) := by
      ring
    _ ≤ 3 ^ s * eulerProduct⁻¹ ^ 2 * ((b + w + 1 : ℕ) : ℝ) ^ (w + 2) *
        (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4 + (((w : ℝ) + 1) / 4 + (-(halfDegree w : ℝ) * b / 4))) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by positivity))
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
        (by positivity)
    _ = _ := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring

/-! ### Width cold kernels and rows -/

/-- The weighted form of `fusionWidthColdKernel`. -/
def weightedWidthColdKernel (s b w : ℕ) (D a α : ℝ) : ℝ :=
  weightedWidthPointingRatio s b w * (D / a) * (2 : ℝ) ^ (α * b)

theorem weightedWidthColdKernel_nonneg (s b w : ℕ) {D a α : ℝ}
    (hD : 0 ≤ D) (ha : 0 < a) : 0 ≤ weightedWidthColdKernel s b w D a α := by
  unfold weightedWidthColdKernel
  exact mul_nonneg (mul_nonneg (weightedWidthPointingRatio_nonneg s b w)
    (div_nonneg hD ha.le)) (by positivity)

theorem weightedWidthColdKernel_mul_left (s b w : ℕ) (c D a α : ℝ) :
    weightedWidthColdKernel s b w (c * D) a α = c * weightedWidthColdKernel s b w D a α := by
  unfold weightedWidthColdKernel
  ring

/-- The weighted form of `fusionWidthColdKernel_eventually`. -/
theorem weightedWidthColdKernel_eventually (s w : ℕ) {D a α : ℝ}
    (hD : 0 ≤ D) (ha : 0 < a) (hgap : α < (halfDegree w : ℝ) / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℕ in atTop,
      weightedWidthColdKernel s b w D a α ≤
        C * (2 : ℝ) ^ (-(((halfDegree w : ℝ) / 4 - α) / 2) * b) := by
  let δ : ℝ := (halfDegree w : ℝ) / 4 - α
  let A : ℝ := ((2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * 3 ^ s) *
    (eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (((w : ℝ) + 1) / 4)) * (D / a)
  have hδ : 0 < δ := sub_pos.mpr hgap
  have hφ := euler_positive
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hbound (b : ℕ) : weightedWidthColdKernel s b w D a α ≤
      A * ((b + w + 1 : ℕ) : ℝ) ^ (w + 2) * (2 : ℝ) ^ (-δ * b) := by
    unfold weightedWidthColdKernel
    calc
      _ ≤ (((2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * 3 ^ s) *
          ((eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (((w : ℝ) + 1) / 4)) *
          ((b + w + 1 : ℕ) : ℝ) ^ (w + 2) * (2 : ℝ) ^ (-(halfDegree w : ℝ) * b / 4))) *
          (D / a) * (2 : ℝ) ^ (α * b) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (weightedWidthPointingRatio_le s b w)
            (div_nonneg hD ha.le)) (by positivity)
      _ = _ := by
        have he : -δ * b = -(halfDegree w : ℝ) * b / 4 + α * b := by dsimp [δ]; ring
        rw [he, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        dsimp [A]
        ring
  refine ⟨A * ((w + 2 : ℕ) : ℝ) ^ (w + 2) + 1, by positivity, ?_⟩
  filter_upwards [eventually_shifted_natpow_mul_exponential_le (w + 1) (w + 2) hδ] with b hb
  have hs : b + (w + 1) = b + w + 1 := by omega
  rw [hs] at hb
  calc
    _ ≤ A * (((b + w + 1 : ℕ) : ℝ) ^ (w + 2) * (2 : ℝ) ^ (-δ * b)) := by
      simpa only [mul_assoc] using hbound b
    _ ≤ A * (((w + 2 : ℕ) : ℝ) ^ (w + 2) * (2 : ℝ) ^ (-(δ / 2) * b)) :=
      mul_le_mul_of_nonneg_left hb hA
    _ ≤ _ := by
      dsimp [δ]
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
        (-(((halfDegree w : ℝ) / 4 - α) / 2) * b)]

theorem weightedWidthColdKernel_shifted_sum (s : ℕ) {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (D a α : ι → ℝ)
    (hD : ∀ i, 0 ≤ D i) (ha : ∀ i, 0 < a i)
    (hgap : ∀ i, α i < (halfDegree (w i) : ℝ) / 4) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      (∑ i, weightedWidthColdKernel s (n - w i) (w i) (D i) (a i) (α i)) ≤
        C * (2 : ℝ) ^ (-κ * (n : ℝ)) := by
  have h := fusion_finite_shifted_decay
    (fun i b => weightedWidthColdKernel s b (w i) (D i) (a i) (α i)) w 1 (fun i => ?_)
  · simpa using h
  · obtain ⟨C, hC, hb⟩ :=
      weightedWidthColdKernel_eventually s (w i) (hD i) (ha i) (hgap i)
    exact ⟨C, ((halfDegree (w i) : ℝ) / 4 - α i) / 2, hC,
      div_pos (sub_pos.mpr (hgap i)) (by norm_num), by simpa using hb⟩

/-- The weighted form of `fusionWidthColdRow`. -/
def weightedWidthColdRow (s : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℕ)
    (D a α : ι → ℝ) (n b : ℕ) : ℝ :=
  ∑ i, if b + w i = n then weightedWidthColdKernel s b (w i) (D i) (a i) (α i) else 0

theorem weightedWidthColdRow_nonneg (s : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℕ)
    (D a α : ι → ℝ) (hD : ∀ i, 0 ≤ D i) (ha : ∀ i, 0 < a i) (n b : ℕ) :
    0 ≤ weightedWidthColdRow s w D a α n b := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact weightedWidthColdKernel_nonneg s b (w i) (hD i) (ha i)
  · exact le_rfl

theorem weightedWidthColdRow_forward (s : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℕ)
    (D a α : ι → ℝ) (hw : ∀ i, 0 < w i) {n b : ℕ} (hnb : n ≤ b) :
    weightedWidthColdRow s w D a α n b = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hi : b + w i ≠ n := by have := hw i; omega
  simp only [if_neg hi]

theorem weightedWidthColdRow_weighted_sum (s : ℕ) {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (D a α : ι → ℝ) (hw : ∀ i, 0 < w i)
    (f : ℕ → ℝ) (n : ℕ) (hn : ∀ i, w i ≤ n) :
    ∑ b ∈ Finset.range n, weightedWidthColdRow s w D a α n b * f b =
      ∑ i, weightedWidthColdKernel s (n - w i) (w i) (D i) (a i) (α i) * f (n - w i) := by
  simp only [weightedWidthColdRow, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hi : n - w i < n := by have := hw i; have := hn i; omega
  rw [Finset.sum_eq_single (n - w i)]
  · rw [if_pos (Nat.sub_add_cancel (hn i))]
  · intro b _ hb
    have hne : b + w i ≠ n := by omega
    simp [hne]
  · simp [Finset.mem_range.mpr hi]

theorem weightedWidthColdRow_decay (s : ℕ) {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (D a α : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hD : ∀ i, 0 ≤ D i) (ha : ∀ i, 0 < a i)
    (hgap : ∀ i, α i < (halfDegree (w i) : ℝ) / 4) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ b ∈ Finset.range n, weightedWidthColdRow s w D a α n b ≤
        C * (2 : ℝ) ^ (-κ * (n : ℝ)) := by
  obtain ⟨C, κ, hC, hκ, hb⟩ := weightedWidthColdKernel_shifted_sum s w D a α hD ha hgap
  refine ⟨C, κ, hC, hκ, ?_⟩
  filter_upwards [hb, Filter.eventually_all.mpr (fun i => eventually_ge_atTop (w i))]
    with n hn hwidth
  have he := weightedWidthColdRow_weighted_sum s w D a α hw (fun _ => 1) n hwidth
  simpa only [mul_one] using he.le.trans (by simpa only [mul_one] using hn)

theorem weightedWidthColdRow_contractive (s : ℕ) {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (D a α : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hD : ∀ i, 0 ≤ D i) (ha : ∀ i, 0 < a i)
    (hgap : ∀ i, α i < (halfDegree (w i) : ℝ) / 4) :
    ∀ᶠ n : ℕ in atTop,
      ∑ b ∈ Finset.range n, weightedWidthColdRow s w D a α n b ≤ 1 / 2 :=
  eventually_half_of_decay (weightedWidthColdRow_decay s w D a α hw hD ha hgap)

/-! ### Physical bounds of arbitrary width -/

/-- The weighted form of `growingQuotientNormalizedPointing`. -/
def weightedQuotientNormalizedPointing (s b w : ℕ) (A : ℝ) : ℝ :=
  ((((b + w).factorial : ℝ) / (b.factorial : ℝ)) / A) / weightedBenchmark s (b + w)

theorem weightedQuotientNormalizedPointing_nonneg (s b w : ℕ) {A : ℝ} (hA : 0 < A) :
    0 ≤ weightedQuotientNormalizedPointing s b w A := by
  have := weightedBenchmark_pos s (b + w)
  unfold weightedQuotientNormalizedPointing
  positivity

theorem weightedQuotientNormalizedPointing_le (s b w : ℕ) {A : ℝ} (hA : 0 < A) :
    weightedQuotientNormalizedPointing s b w A ≤ growingQuotientNormalizedPointing b w A := by
  unfold weightedQuotientNormalizedPointing growingQuotientNormalizedPointing
  exact div_le_div_of_nonneg_left (by positivity) (exactBenchmark_pos _)
    (exactBenchmark_le_weightedBenchmark s _)

/-- The physical order sum against the complete source sums. -/
theorem fusionPhysical_completeSource_orderSum {w b : ℕ}
    (U : Subgroup (Equiv.Perm (Fin w)))
    (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop) (hP : FusionOrbitNatural U P) (s : ℕ) :
    (∑ᶠ K : FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P), (Nat.card K.1 : ℝ) ^ s) /
        weightedBenchmark s (b + w) ≤
      (Nat.card U : ℝ) ^ s * weightedQuotientNormalizedPointing s b w
        (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) *
      ∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * fusionCompleteSourceSum U P J := by
  have hphysical := fusionPhysical_original_orderSum U P hP s
  have hfJ : Fintype.ofFinite (Subgroup (Equiv.Perm (Fin b))) =
      (inferInstance : Fintype (Subgroup (Equiv.Perm (Fin b)))) := Subsingleton.elim _ _
  have hfU : Fintype.ofFinite (Subgroup U) =
      (inferInstance : Fintype (Subgroup U)) := Subsingleton.elim _ _
  rw [hfJ, hfU] at hphysical
  have hn := div_le_div_of_nonneg_right hphysical (weightedBenchmark_pos s (b + w)).le
  simp only [Fintype.card_fin, Nat.add_comm w b] at hn
  refine hn.trans_eq ?_
  have hswap : (∑ N : {N : Subgroup U // N.Normal}, ∑ J : Subgroup (Equiv.Perm (Fin b)),
      (Nat.card J : ℝ) ^ s * fusionSurvivingEpiCount U P N J) =
      ∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s *
        fusionCompleteSourceSum U P J := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro J _
    rw [fusionCompleteSourceSum, Finset.mul_sum]
  rw [hswap]
  unfold weightedQuotientNormalizedPointing
  ring

/-- The weighted form of `fusionPhysical_summedSource_normalized_bound`. -/
theorem fusionPhysical_summedSource_orderSum {w b : ℕ}
    (U : Subgroup (Equiv.Perm (Fin w)))
    (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop) (hP : FusionOrbitNatural U P) (s : ℕ)
    (B : ℝ) (hsum : (∑ J : Subgroup (Equiv.Perm (Fin b)),
      (Nat.card J : ℝ) ^ s * fusionCompleteSourceSum U P J) ≤ B) :
    (∑ᶠ K : FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P), (Nat.card K.1 : ℝ) ^ s) /
        weightedBenchmark s (b + w) ≤
      (Nat.card U : ℝ) ^ s * weightedQuotientNormalizedPointing s b w
        (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) * B := by
  have hA : (0 : ℝ) < Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) := by
    exact_mod_cast (Nat.card_pos (α := Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))))
  have hp := weightedQuotientNormalizedPointing_nonneg s b w hA
  exact (fusionPhysical_completeSource_orderSum U P hP s).trans
    (mul_le_mul_of_nonneg_left hsum (by positivity))

/-- The weighted form of `fusionWidthPhysical_bound`. -/
theorem fusionWidthPhysical_orderSum {w : ℕ}
    (U : Subgroup (Equiv.Perm (Fin w))) (b : ℕ)
    (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop) (hP : FusionOrbitNatural U P) (s : ℕ)
    (D α : {N : Subgroup U // N.Normal} → ℝ)
    (henvelope : ∀ N J, fusionSurvivingEpiCount U P N J ≤ D N * (2 : ℝ) ^ (α N * b)) :
    (∑ᶠ K : FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P), (Nat.card K.1 : ℝ) ^ s) /
      weightedBenchmark s (b + w) ≤
      ∑ N : {N : Subgroup U // N.Normal},
        weightedWidthColdKernel s b w ((Nat.card U : ℝ) ^ s * D N)
          (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) (α N) *
          orderMomentRatio s b := by
  let a : ℝ := Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w))))
  have hsum : (∑ J : Subgroup (Equiv.Perm (Fin b)),
      (Nat.card J : ℝ) ^ s * fusionCompleteSourceSum U P J) ≤
      (∑ N : {N : Subgroup U // N.Normal}, D N * (2 : ℝ) ^ (α N * b)) * orderMoment s b := by
    rw [orderMoment_eq_fintype_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro J _
    rw [fusionCompleteSourceSum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro N _
    have := mul_le_mul_of_nonneg_left (henvelope N J)
      (show (0 : ℝ) ≤ (Nat.card J : ℝ) ^ s by positivity)
    linarith
  apply (fusionPhysical_summedSource_orderSum U P hP s _ hsum).trans_eq
  have hb := ne_of_gt (weightedBenchmark_pos s b)
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro N _
  unfold weightedQuotientNormalizedPointing weightedWidthColdKernel weightedWidthPointingRatio
    orderMomentRatio
  field_simp

/-! ### The complete-quotient moment -/

/-- The weighted form of `completeQuotientWeight_moment_le`. -/
theorem completeQuotientWeight_orderMoment_le {R : Type*} [Group R] [Finite R] {v : ℕ}
    (ρ : R →* Equiv.Perm (Fin v)) (hρ : Function.Injective ρ) (s b q : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        (Nat.card J : ℝ) ^ s * completeQuotientWeight (R := R) J ^ q) ≤
      orderMoment s (b + q * v) := by
  have hinj := jointCompleteQuotientPermutationGraph_injective ρ hρ b q
  have hweight : ∀ d : JointCompleteQuotientData (Equiv.Perm (Fin b)) R q,
      (Nat.card d.1 : ℝ) ^ s ≤
        (Nat.card (jointCompleteQuotientPermutationGraph ρ b q d) : ℝ) ^ s := by
    intro d
    apply pow_le_pow_left₀ (by positivity)
    have h1 : Nat.card (jointCompleteQuotientPermutationGraph ρ b q d) =
        Nat.card (jointCompleteQuotientGraph d) :=
      Subgroup.card_map_of_injective (jointDisjointFiniteAction_injective ρ hρ b q)
    have h2 : Nat.card d.1 ≤ Nat.card (jointCompleteQuotientGraph d) := by
      have hs := Nat.card_le_card_of_surjective _
        ((MonoidHom.snd ((Fin q → R)) (Equiv.Perm (Fin b))).subgroupMap_surjective
          (jointCompleteQuotientGraph d))
      rwa [jointCompleteQuotientGraph_source d] at hs
    rw [h1]
    exact_mod_cast h2
  have hle : ∑ᶠ d : JointCompleteQuotientData (Equiv.Perm (Fin b)) R q,
      (Nat.card d.1 : ℝ) ^ s ≤ orderMoment s (b + q * v) :=
    finsum_le_of_injective hinj (fun _ => by positivity) hweight
  refine le_of_eq_of_le ?_ hle
  letI : ∀ J : Subgroup (Equiv.Perm (Fin b)), Fintype (Fin q → CompleteQuotientMap J R) :=
    fun J => Fintype.ofFinite _
  rw [finsum_sigma_eq, finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro J _
  rw [finsum_eq_sum_of_fintype]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin, completeQuotientMap_card]
  unfold completeQuotientWeight
  push_cast
  ring

/-- The weighted form of `fusionPhysical_completeQuotient_normalized_bound`. -/
theorem fusionPhysical_completeQuotient_orderSum
    {R : Type*} [Group R] [Finite R] {w v b q : ℕ}
    (U : Subgroup (Equiv.Perm (Fin w)))
    (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop) (hP : FusionOrbitNatural U P) (s : ℕ)
    (ρR : R →* Equiv.Perm (Fin v)) (hρR : Function.Injective ρR)
    (D t : ℝ) (hD : 0 ≤ D) (ht : 0 < t) (hq : 1 ≤ q)
    (henvelope : ∀ J, fusionCompleteSourceSum U P J ≤ D * completeQuotientWeight (R := R) J) :
    (∑ᶠ K : FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P), (Nat.card K.1 : ℝ) ^ s) /
        weightedBenchmark s (b + w) ≤
      (Nat.card U : ℝ) ^ s * weightedQuotientNormalizedPointing s b w
        (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) *
      (D / t ^ (q - 1) * orderMoment s (b + q * v) + orderMoment s b * D * t) := by
  have hlocal := weighted_hot_cold_sum_le
    (fun J : Subgroup (Equiv.Perm (Fin b)) => (Nat.card J : ℝ) ^ s)
    (fusionCompleteSourceSum U P) (completeQuotientWeight (R := R))
    (fun _ => by positivity) hD ht (completeQuotientWeight_nonneg (R := R)) henvelope hq
    (completeQuotientWeight_orderMoment_le ρR hρR s b q)
  rw [← orderMoment_eq_fintype_sum] at hlocal
  exact fusionPhysical_summedSource_orderSum U P hP s _ hlocal

/-- The weighted form of `fusionPhysical_growingQuotient_kernel_bound`. The hot kernel is the
unweighted one applied to the order moments. -/
theorem fusionPhysical_growingQuotient_orderKernel_bound
    {R : Type*} [Group R] [Finite R] {w v b : ℕ}
    (U : Subgroup (Equiv.Perm (Fin w)))
    (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop) (hP : FusionOrbitNatural U P) (s : ℕ)
    (ρR : R →* Equiv.Perm (Fin v)) (hρR : Function.Injective ρR)
    (D η δ c : ℝ) (hD : 0 ≤ D)
    (henvelope : ∀ J, fusionCompleteSourceSum U P J ≤
      (D * (2 : ℝ) ^ (η * b)) * completeQuotientWeight (R := R) J) :
    (∑ᶠ K : FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P), (Nat.card K.1 : ℝ) ^ s) /
        weightedBenchmark s (b + w) ≤
      (Nat.card U : ℝ) ^ s *
        (growingQuotientHotKernel (orderMoment s) b w v D
            (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) η δ c +
          weightedWidthColdKernel s b w D
            (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) (η + c) *
            orderMomentRatio s b) := by
  let q := growingQuotientMoment δ (v : ℝ) (b : ℝ)
  let A : ℝ := Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w))))
  have hA : 0 < A := by
    dsimp [A]
    exact_mod_cast (Nat.card_pos (α := Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))))
  have hq : 1 ≤ q := growingQuotientMoment_pos δ (v : ℝ) (b : ℝ)
  have hfactor : 0 ≤ D * (2 : ℝ) ^ (η * b) := mul_nonneg hD (by positivity)
  have ht := growingQuotientThreshold_pos c b
  have hbound := fusionPhysical_completeQuotient_orderSum U P hP s ρR hρR
    (D * (2 : ℝ) ^ (η * b)) (growingQuotientThreshold c b) hfactor ht hq henvelope
  have hm : 0 ≤ orderMoment s (b + q * v) := by
    rw [orderMoment_eq_fintype_sum]
    positivity
  have hhot : weightedQuotientNormalizedPointing s b w A *
      (D * (2 : ℝ) ^ (η * b) / growingQuotientThreshold c b ^ (q - 1) *
        orderMoment s (b + q * v)) ≤
      growingQuotientHotKernel (orderMoment s) b w v D A η δ c := by
    rw [← growingQuotient_hot_identity]
    apply mul_le_mul_of_nonneg_right (weightedQuotientNormalizedPointing_le s b w hA)
    have := growingQuotientThreshold_pos c b
    positivity
  have hcold : weightedQuotientNormalizedPointing s b w A *
      (orderMoment s b * (D * (2 : ℝ) ^ (η * b)) * growingQuotientThreshold c b) =
      weightedWidthColdKernel s b w D A (η + c) * orderMomentRatio s b := by
    have hb := ne_of_gt (weightedBenchmark_pos s b)
    unfold weightedQuotientNormalizedPointing growingQuotientThreshold
      weightedWidthColdKernel weightedWidthPointingRatio orderMomentRatio
    have hp : (2 : ℝ) ^ (η * b) * (2 : ℝ) ^ (c * b) = (2 : ℝ) ^ ((η + c) * b) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rw [show orderMoment s b * (D * (2 : ℝ) ^ (η * b)) * (2 : ℝ) ^ (c * b) =
      orderMoment s b * D * ((2 : ℝ) ^ (η * b) * (2 : ℝ) ^ (c * b)) by ring, hp]
    field_simp
  change _ ≤ (Nat.card U : ℝ) ^ s * (growingQuotientHotKernel (orderMoment s) b w v D A η δ c +
    weightedWidthColdKernel s b w D A (η + c) * orderMomentRatio s b)
  refine hbound.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add]
  refine add_le_add ?_ hcold.le
  simpa only [q, growingQuotientGraphDegree] using hhot

end SymmetricSubgroupAsymptotics.OrderMoments

end
