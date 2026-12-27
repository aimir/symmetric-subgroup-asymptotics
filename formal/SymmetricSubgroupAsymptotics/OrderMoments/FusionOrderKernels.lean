module

public import SymmetricSubgroupAsymptotics.OrderMoments.FusionOrderSums
public import SymmetricSubgroupAsymptotics.Capacity.FusionDirectDecay
public import SymmetricSubgroupAsymptotics.Capacity.FusionShiftedMenu

@[expose] public section

/-!
# The fusion kernels against the weighted benchmark

The weighted forms of the cold, hot, and direct fusion kernels. The weighted pointing ratio
`(b+2h)!/b! · B_s(b) / B_s(b+2h)` is at most `2^{s²/4}` times the bound of the unweighted one
(`weightedPointingRatio_le`), so every cold and direct kernel decays at the same rate. The
hot kernels need only the crude bound `|H| ≤ n!`: the weighted benchmark is at least the
unweighted one (`exactBenchmark_le_weightedBenchmark`), and the order moment keeps the coarse
exponent `1/16 + o(1)` (`fusionCoarseEstimate_orderMoment`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-! ### The weighted benchmark dominates the unweighted one -/

theorem quarticCoefficient_mono {α β γ α' β' γ' : ℚ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hαα : α ≤ α') (hββ : β ≤ β') (hγγ : γ ≤ γ') (r : ℕ) :
    quarticCoefficient α β γ r ≤ quarticCoefficient α' β' γ' r := by
  unfold quarticCoefficient quarticSummand
  apply Finset.sum_le_sum; intro a _
  apply Finset.sum_le_sum; intro b _
  apply Finset.sum_le_sum; intro d _
  split_ifs
  · unfold quarticTerm
    have h1 : α ^ a / a.factorial ≤ α' ^ a / a.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hα hαα a) (by positivity)
    have h2 : β ^ b / b.factorial ≤ β' ^ b / b.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hβ hββ b) (by positivity)
    have h3 : γ ^ d / d.factorial ≤ γ' ^ d / d.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hγ hγγ d) (by positivity)
    have hα' : 0 ≤ α' := hα.trans hαα
    have hβ' : 0 ≤ β' := hβ.trans hββ
    apply mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity)
      (by positivity)
  · exact le_rfl

theorem criticalCoefficient_le_weighted (s r : ℕ) :
    criticalCoefficient r ≤ weightedCriticalCoefficient s r := by
  rw [← weightedCriticalCoefficient_zero]
  unfold weightedCriticalCoefficient
  have h1 : (1 : ℚ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  apply quarticCoefficient_mono (by norm_num) (by norm_num) (by norm_num) le_rfl
  · simp only [pow_zero]; linarith
  · simp only [pow_zero]; linarith

theorem binaryGaussianSum_le_weighted (s r : ℕ) :
    binaryGaussianSum r ≤ weightedGaussianSum s r := by
  rw [← weightedGaussianSum_zero]
  unfold weightedGaussianSum
  apply Finset.sum_le_sum
  intro k hk
  have hpos : 0 ≤ binaryGaussianCoefficient r k :=
    (binaryGaussianCoefficient_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).le
  apply mul_le_mul_of_nonneg_left _ hpos
  simp only [zero_mul, pow_zero]
  exact one_le_pow₀ (by norm_num)

theorem exactBenchmark_le_weightedBenchmark (s n : ℕ) :
    exactBenchmark n ≤ weightedBenchmark s n := by
  rw [← weightedBenchmark_zero]
  unfold weightedBenchmark
  have hG : (weightedGaussianSum 0 (halfDegree n) : ℝ) ≤ weightedGaussianSum s (halfDegree n) := by
    rw [weightedGaussianSum_zero]
    exact_mod_cast binaryGaussianSum_le_weighted s _
  have hP : (weightedParityCoefficient 0 (parity n) (halfDegree n) : ℝ) ≤
      weightedParityCoefficient s (parity n) (halfDegree n) := by
    have h : weightedParityCoefficient 0 (parity n) (halfDegree n) ≤
        weightedParityCoefficient s (parity n) (halfDegree n) := by
      unfold weightedParityCoefficient
      rw [weightedCriticalCoefficient_zero]
      apply add_le_add (criticalCoefficient_le_weighted s _)
      split_ifs
      · rw [weightedCriticalCoefficient_zero]
        apply div_le_div_of_nonneg_right _ (by norm_num)
        simp only [pow_zero, one_mul]
        exact (criticalCoefficient_le_weighted s _).trans
          (le_mul_of_one_le_left (weightedCriticalCoefficient_nonneg s _)
            (one_le_pow₀ (by norm_num)))
      · exact le_rfl
    exact_mod_cast h
  have hG0 : (0 : ℝ) < weightedGaussianSum 0 (halfDegree n) := by
    exact_mod_cast weightedGaussianSum_pos 0 _
  have hP0 : (0 : ℝ) < weightedParityCoefficient 0 (parity n) (halfDegree n) := by
    exact_mod_cast weightedParityCoefficient_pos 0 _ _
  have hGs : (0 : ℝ) < weightedGaussianSum s (halfDegree n) := by
    exact_mod_cast weightedGaussianSum_pos s _
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  exact mul_le_mul (mul_le_mul_of_nonneg_left hG hf.le) hP hP0.le (mul_pos hf hGs).le

/-! ### The crude order bound keeps the coarse exponent -/

theorem orderMoment_eq_fintype_sum (s b : ℕ) :
    orderMoment s b = ∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s := by
  unfold orderMoment
  exact finsum_eq_sum_of_fintype _

theorem orderMoment_le (s n : ℕ) :
    orderMoment s n ≤ ((n.factorial : ℝ) ^ s) * subgroupCount n := by
  rw [orderMoment_eq_fintype_sum, subgroupCount, Nat.card_eq_fintype_card,
    ← Finset.card_univ, mul_comm]
  have hperm : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    simp [Nat.card_eq_fintype_card, Fintype.card_perm]
  have h : ∀ J ∈ (Finset.univ : Finset (Subgroup (Equiv.Perm (Fin n)))),
      (Nat.card J : ℝ) ^ s ≤ (n.factorial : ℝ) ^ s := by
    intro J _
    apply pow_le_pow_left₀ (by positivity)
    have hJ : Nat.card J ≤ Nat.card (Equiv.Perm (Fin n)) := Subgroup.card_le_card_group J
    rw [hperm] at hJ
    exact_mod_cast hJ
  have := Finset.sum_le_card_nsmul _ _ _ h
  rw [nsmul_eq_mul] at this
  exact this

theorem fusionCoarseEstimate_orderMoment (s : ℕ)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    FusionCoarseEstimate (orderMoment s) := by
  intro ε hε
  filter_upwards [hcoarse (ε / 2) (by positivity),
    eventually_exponential_le_inv_rpow (show 0 < ε / 2 by positivity) (s : ℝ),
    eventually_ge_atTop 1] with n hn hpow hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hns : (n : ℝ) ^ s ≤ (2 : ℝ) ^ (ε / 2 * (n : ℝ)) := by
    rw [Real.rpow_natCast] at hpow
    have h2 : (2 : ℝ) ^ (ε / 2 * (n : ℝ)) * (2 : ℝ) ^ (-(ε / 2) * (n : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num)]
      simp
    have hp : (0 : ℝ) < (n : ℝ) ^ s := by positivity
    rw [le_div_iff₀ hp] at hpow
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (ε / 2 * (n : ℝ)),
      Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(ε / 2) * (n : ℝ))]
  have hfact : ((n.factorial : ℝ) ^ s) ≤ (2 : ℝ) ^ (ε / 2 * (n : ℝ) ^ 2) := by
    have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    calc
      ((n.factorial : ℝ) ^ s) ≤ ((n : ℝ) ^ n) ^ s := pow_le_pow_left₀ (by positivity) h1 s
      _ = ((n : ℝ) ^ s) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ ((2 : ℝ) ^ (ε / 2 * (n : ℝ))) ^ n := pow_le_pow_left₀ (by positivity) hns n
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1
        ring
  calc
    orderMoment s n ≤ ((n.factorial : ℝ) ^ s) * subgroupCount n := orderMoment_le s n
    _ ≤ (2 : ℝ) ^ (ε / 2 * (n : ℝ) ^ 2) * (2 : ℝ) ^ ((1 / 16 + ε / 2) * (n : ℝ) ^ 2) :=
      mul_le_mul hfact hn (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring

/-! ### The weighted pointing ratio -/

theorem weightedParityCoefficient_shift_le (s ε k h : ℕ) :
    weightedParityCoefficient s ε k ≤
      (2 * ((k + h : ℕ) : ℚ)) ^ h * weightedParityCoefficient s ε (k + h) := by
  unfold weightedParityCoefficient
  rw [mul_add]
  apply add_le_add (weightedCriticalCoefficient_shift_le s k h)
  split_ifs with h1 h2 h2
  · have hshift := weightedCriticalCoefficient_shift_le s (k - 1) h
    have hk : k - 1 + h = k + h - 1 := by omega
    rw [hk] at hshift
    have hmono : (2 * ((k - 1 + h : ℕ) : ℚ)) ^ h ≤ (2 * ((k + h : ℕ) : ℚ)) ^ h := by
      apply pow_le_pow_left₀ (by positivity)
      have : ((k - 1 + h : ℕ) : ℚ) ≤ ((k + h : ℕ) : ℚ) := by exact_mod_cast (by omega)
      linarith
    rw [hk] at hmono
    have hc := weightedCriticalCoefficient_nonneg s (k + h - 1)
    calc
      3 ^ s * weightedCriticalCoefficient s (k - 1) / 6 ≤
          3 ^ s * ((2 * ((k + h - 1 : ℕ) : ℚ)) ^ h *
            weightedCriticalCoefficient s (k + h - 1)) / 6 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_left hshift (by positivity)
      _ ≤ 3 ^ s * ((2 * ((k + h : ℕ) : ℚ)) ^ h *
            weightedCriticalCoefficient s (k + h - 1)) / 6 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hmono hc
      _ = _ := by ring
  · exfalso
    exact h2 ⟨h1.1, by omega⟩
  · exact mul_nonneg (by positivity)
      (div_nonneg (mul_nonneg (by positivity) (weightedCriticalCoefficient_nonneg _ _))
        (by norm_num))
  · simp

/-- The weighted pointing ratio `(b+2h)!/b! · B_s(b)/B_s(b+2h)`. -/
def weightedPointingRatio (s b h : ℕ) : ℝ :=
  ((b + 2 * h).factorial : ℝ) / (b.factorial : ℝ) * weightedBenchmark s b /
    weightedBenchmark s (b + 2 * h)

theorem weightedPointingRatio_nonneg (s b h : ℕ) : 0 ≤ weightedPointingRatio s b h := by
  unfold weightedPointingRatio
  have hb := weightedBenchmark_pos s b
  have hn := weightedBenchmark_pos s (b + 2 * h)
  positivity

theorem weightedPointingRatio_eq (s b h : ℕ) :
    weightedPointingRatio s b h =
      ((weightedGaussianSum s (halfDegree b) : ℝ) / weightedGaussianSum s (halfDegree b + h)) *
      ((weightedParityCoefficient s (parity b) (halfDegree b) : ℝ) /
        weightedParityCoefficient s (parity b) (halfDegree b + h)) := by
  have hr : halfDegree (b + 2 * h) = halfDegree b + h := by unfold halfDegree; omega
  have hp : parity (b + 2 * h) = parity b := by unfold parity; omega
  unfold weightedPointingRatio weightedBenchmark
  rw [hr, hp]
  have hf : (b.factorial : ℝ) ≠ 0 := by positivity
  have hF : ((b + 2 * h).factorial : ℝ) ≠ 0 := by positivity
  have hG : (weightedGaussianSum s (halfDegree b + h) : ℝ) ≠ 0 := by
    exact_mod_cast (weightedGaussianSum_pos s _).ne'
  have hP : (weightedParityCoefficient s (parity b) (halfDegree b + h) : ℝ) ≠ 0 := by
    exact_mod_cast (weightedParityCoefficient_pos s _ _).ne'
  field_simp

/-- The weighted pointing ratio is at most `2^{s²/4}` times the bound of the unweighted one
(`fusionPointingRatio_le`). -/
theorem weightedPointingRatio_le (s b h : ℕ) :
    weightedPointingRatio s b h ≤
      (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * ((eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (((h : ℝ) + 1) / 4)) *
        (((b + 2 * h + 1 : ℕ) : ℝ) ^ (h + 1)) *
          (2 : ℝ) ^ (-(h : ℝ) * b / 4 - (h : ℝ) ^ 2 / 4)) := by
  rw [weightedPointingRatio_eq]
  have hφ := euler_positive
  have hk' : b ≤ 2 * halfDegree b + 1 := by unfold halfDegree; omega
  have hcoeff : (weightedParityCoefficient s (parity b) (halfDegree b) : ℝ) /
      weightedParityCoefficient s (parity b) (halfDegree b + h) ≤
        (2 * ((halfDegree b + h : ℕ) : ℝ)) ^ h := by
    have hp : 0 < (weightedParityCoefficient s (parity b) (halfDegree b + h) : ℝ) := by
      exact_mod_cast weightedParityCoefficient_pos s _ _
    apply (div_le_iff₀ hp).mpr
    exact_mod_cast weightedParityCoefficient_shift_le s (parity b) (halfDegree b) h
  have hgauss : (weightedGaussianSum s (halfDegree b) : ℝ) /
      weightedGaussianSum s (halfDegree b + h) ≤
      eulerProduct⁻¹ ^ 2 * ((halfDegree b : ℝ) + 1) *
        (2 : ℝ) ^ (-(h : ℝ) * halfDegree b / 2 - (h : ℝ) ^ 2 / 4 + (s : ℝ) ^ 2 / 4 + 1 / 4) := by
    apply (weightedGaussianRatio_le s (halfDegree b) h).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (Nat.cast_nonneg (α := ℝ) h)]
  have hpoly : ((halfDegree b : ℝ) + 1) * (2 * ((halfDegree b + h : ℕ) : ℝ)) ^ h ≤
      ((b + 2 * h + 1 : ℕ) : ℝ) ^ (h + 1) := by
    rw [pow_succ']
    have ha : (halfDegree b : ℝ) + 1 ≤ ((b + 2 * h + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show halfDegree b + 1 ≤ b + 2 * h + 1 by unfold halfDegree; omega)
    have hb : 2 * ((halfDegree b + h : ℕ) : ℝ) ≤ ((b + 2 * h + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * (halfDegree b + h) ≤ b + 2 * h + 1 by unfold halfDegree; omega)
    exact mul_le_mul ha (pow_le_pow_left₀ (by positivity) hb h) (by positivity) (by positivity)
  have he : -(h : ℝ) * halfDegree b / 2 - (h : ℝ) ^ 2 / 4 + (s : ℝ) ^ 2 / 4 + 1 / 4 ≤
      (s : ℝ) ^ 2 / 4 + (((h : ℝ) + 1) / 4 + (-(h : ℝ) * b / 4 - (h : ℝ) ^ 2 / 4)) := by
    have hkR : (b : ℝ) ≤ 2 * (halfDegree b : ℝ) + 1 := by exact_mod_cast hk'
    nlinarith [mul_nonneg (show 0 ≤ (h : ℝ) by positivity) (sub_nonneg.mpr hkR)]
  calc
    _ ≤ (eulerProduct⁻¹ ^ 2 * ((halfDegree b : ℝ) + 1) *
        (2 : ℝ) ^ (-(h : ℝ) * halfDegree b / 2 - (h : ℝ) ^ 2 / 4 + (s : ℝ) ^ 2 / 4 + 1 / 4)) *
        (2 * ((halfDegree b + h : ℕ) : ℝ)) ^ h := by
      have h1 : (0 : ℝ) ≤ (weightedParityCoefficient s (parity b) (halfDegree b) : ℝ) /
          weightedParityCoefficient s (parity b) (halfDegree b + h) := by
        apply div_nonneg
        · exact_mod_cast (weightedParityCoefficient_pos s _ _).le
        · exact_mod_cast (weightedParityCoefficient_pos s _ _).le
      exact mul_le_mul hgauss hcoeff h1 (by positivity)
    _ = eulerProduct⁻¹ ^ 2 * (((halfDegree b : ℝ) + 1) *
        (2 * ((halfDegree b + h : ℕ) : ℝ)) ^ h) *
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

/-- The weighted form of `fusionColdKernel`. -/
def weightedColdKernel (s b h : ℕ) (D a g : ℝ) : ℝ :=
  weightedPointingRatio s b h * (D / a) * (2 : ℝ) ^ (((h : ℝ) / 4 - g / 16) * b)

theorem weightedColdKernel_nonneg (s b h : ℕ) {D a g : ℝ} (hD : 0 ≤ D) (ha : 0 < a) :
    0 ≤ weightedColdKernel s b h D a g := by
  unfold weightedColdKernel
  have := weightedPointingRatio_nonneg s b h
  positivity

theorem weightedColdKernel_le (s b h : ℕ) {D a g : ℝ} (hD : 0 ≤ D) (ha : 0 < a) :
    weightedColdKernel s b h D a g ≤
      ((2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (((h : ℝ) + 1) / 4) *
        (D / a)) * ((b + 2 * h + 1 : ℕ) : ℝ) ^ (h + 1) * (2 : ℝ) ^ (-(g / 16) * b) := by
  have hφ := euler_positive
  unfold weightedColdKernel
  calc
    _ ≤ (((2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * ((eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (((h : ℝ) + 1) / 4)) *
        ((b + 2 * h + 1 : ℕ) : ℝ) ^ (h + 1) * (2 : ℝ) ^ (-(h : ℝ) * b / 4 - (h : ℝ) ^ 2 / 4))) *
        (D / a)) * (2 : ℝ) ^ (((h : ℝ) / 4 - g / 16) * b) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (weightedPointingRatio_le s b h) (div_nonneg hD ha.le))
        (by positivity)
    _ = ((2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (((h : ℝ) + 1) / 4) *
        (D / a)) * ((b + 2 * h + 1 : ℕ) : ℝ) ^ (h + 1) *
          (2 : ℝ) ^ (-(h : ℝ) ^ 2 / 4 - (g / 16) * b) := by
      have he : -(h : ℝ) ^ 2 / 4 - (g / 16) * b =
          (-(h : ℝ) * b / 4 - (h : ℝ) ^ 2 / 4) + (((h : ℝ) / 4 - g / 16) * b) := by ring
      rw [he, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [sq_nonneg (h : ℝ)]))
      (by positivity)

theorem weightedColdKernel_eventually (s h : ℕ) {D a g : ℝ}
    (hD : 0 ≤ D) (ha : 0 < a) (hg : 0 < g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℕ in atTop,
      weightedColdKernel s b h D a g ≤ C * (2 : ℝ) ^ (-(g / 32) * b) := by
  let A : ℝ := (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * eulerProduct⁻¹ ^ 2 *
    (2 : ℝ) ^ (((h : ℝ) + 1) / 4) * (D / a)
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
      simpa [A, mul_assoc] using weightedColdKernel_le s b h hD ha
    _ ≤ A * (((2 * h + 2 : ℕ) : ℝ) ^ (h + 1) * (2 : ℝ) ^ (-(g / 32) * b)) :=
      mul_le_mul_of_nonneg_left hb hA
    _ ≤ _ := by nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(g / 32) * b)]

theorem weightedColdKernel_finite_sum (s : ℕ) {ι : Type*} [Fintype ι]
    (h : ι → ℕ) (D a g : ι → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hD : ∀ i, 0 ≤ D i) (ha : ∀ i, 0 < a i) (hg : ∀ i, γ ≤ g i) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℕ in atTop,
      (∑ i, weightedColdKernel s b (h i) (D i) (a i) (g i)) ≤
        C * (2 : ℝ) ^ (-(γ / 32) * b) := by
  choose C hC hbound using fun i ↦ weightedColdKernel_eventually s (h i) (hD i) (ha i)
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

theorem weightedColdKernel_shifted_finite_sum (s : ℕ) {ι : Type*} [Fintype ι]
    (h : ι → ℕ) (D a g : ι → ℝ)
    (hD : ∀ i, 0 ≤ D i) (ha : ∀ i, 0 < a i) (hg : ∀ i, 0 < g i) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ i, weightedColdKernel s (n - 2 * h i) (h i) (D i) (a i) (g i) ≤
        C * (2 : ℝ) ^ (-κ * (n : ℝ)) := by
  have hdecay := fusion_finite_shifted_decay
    (fun i b => weightedColdKernel s b (h i) (D i) (a i) (g i)) (fun i => 2 * h i) 1
    (fun i => ?_)
  · simpa only [pow_one] using hdecay
  · obtain ⟨C, hC, hbound⟩ := weightedColdKernel_eventually s (h i) (hD i) (ha i) (hg i)
    exact ⟨C, g i / 32, hC, div_pos (hg i) (by norm_num),
      by simpa only [pow_one] using hbound⟩

/-! ### Normalized pointing -/

/-- The weighted form of `fusionNormalizedPointing`. -/
def weightedNormalizedPointing (s b h : ℕ) (a : ℝ) : ℝ :=
  (((b + 2 * h).factorial : ℝ) / ((b.factorial : ℝ) * a)) / weightedBenchmark s (b + 2 * h)

theorem weightedNormalizedPointing_nonneg (s b h : ℕ) {a : ℝ} (ha : 0 < a) :
    0 ≤ weightedNormalizedPointing s b h a := by
  have hn := weightedBenchmark_pos s (b + 2 * h)
  unfold weightedNormalizedPointing
  positivity

theorem weightedNormalizedPointing_le (s b h : ℕ) {a : ℝ} (ha : 0 < a) :
    weightedNormalizedPointing s b h a ≤ fusionNormalizedPointing b h a := by
  unfold weightedNormalizedPointing fusionNormalizedPointing
  exact div_le_div_of_nonneg_left (by positivity) (exactBenchmark_pos _)
    (exactBenchmark_le_weightedBenchmark s _)

theorem weightedKernel_cold_identity (s b h v : ℕ) (D a e x : ℝ) :
    weightedNormalizedPointing s b h a * (x * fusionLocalFactor b h v D e *
      fusionLocalThreshold b v e) =
      weightedColdKernel s b h D a (16 * e) * (x / weightedBenchmark s b) := by
  have hb := ne_of_gt (weightedBenchmark_pos s b)
  unfold weightedNormalizedPointing fusionLocalFactor fusionLocalThreshold
    weightedColdKernel weightedPointingRatio
  have he : ((((2 * h : ℕ) : ℝ) - (v : ℝ) - 16 * e) / 8 * (b : ℝ)) +
      (((v : ℝ) / 8 + e) * (b : ℝ)) = (((h : ℝ) / 4 - (16 * e) / 16) * (b : ℝ)) := by
    push_cast
    ring
  rw [← he, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  field_simp

/-- The hot part: the weighted normalized hot term is at most the unweighted hot kernel of
the order moment. -/
theorem weightedKernel_hot_le (s b h v : ℕ) {D a e : ℝ} (hD : 0 ≤ D) (ha : 0 < a) :
    weightedNormalizedPointing s b h a *
      (fusionLocalFactor b h v D e /
        (fusionLocalThreshold b v e) ^ (fusionMoment e v b - 1) *
          orderMoment s (b + fusionMoment e v b * v)) ≤
      fusionHotKernel (orderMoment s) b h v D a e := by
  rw [← fusionKernel_hot_identity]
  apply mul_le_mul_of_nonneg_right (weightedNormalizedPointing_le s b h ha)
  have hm : 0 ≤ orderMoment s (b + fusionMoment e v b * v) := by
    rw [orderMoment_eq_fintype_sum]
    positivity
  have := fusionLocalThreshold_pos b v e
  unfold fusionLocalFactor
  positivity

/-! ### Direct kernels -/

/-- The weighted form of `fusionDirectKernel`. -/
def weightedDirectKernel (s b h v : ℕ) (D a e : ℝ) : ℝ :=
  weightedNormalizedPointing s b h a * fusionLocalFactor b h v D e * weightedBenchmark s (b + v)

theorem weightedDirectKernel_nonneg (s b h v : ℕ) {D a e : ℝ}
    (hD : 0 ≤ D) (ha : 0 < a) : 0 ≤ weightedDirectKernel s b h v D a e := by
  have hp := weightedNormalizedPointing_nonneg s b h ha
  have hb := weightedBenchmark_pos s (b + v)
  unfold weightedDirectKernel fusionLocalFactor
  positivity

theorem weightedDirectKernel_identity (s b h v : ℕ) (D a e x : ℝ) :
    weightedNormalizedPointing s b h a * (fusionLocalFactor b h v D e * x) =
      weightedDirectKernel s b h v D a e * (x / weightedBenchmark s (b + v)) := by
  have hb := ne_of_gt (weightedBenchmark_pos s (b + v))
  unfold weightedDirectKernel
  field_simp

/-- The weighted form of `fusionDirect_local_sum_le`: the first moment carries `|J|^s`. -/
theorem weightedDirect_local_sum_le (s b h v : ℕ)
    (f Φ : Subgroup (Equiv.Perm (Fin b)) → ℝ)
    {D a e : ℝ} (hD : 0 ≤ D) (ha : 0 < a)
    (henvelope : ∀ J, f J ≤ fusionLocalFactor b h v D e * Φ J)
    (hmoment : (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * Φ J) ≤
      orderMoment s (b + v)) :
    weightedNormalizedPointing s b h a *
        (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * f J) ≤
      weightedDirectKernel s b h v D a e * orderMomentRatio s (b + v) := by
  have hf : 0 ≤ fusionLocalFactor b h v D e := by
    unfold fusionLocalFactor
    positivity
  have hsum : (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * f J) ≤
      fusionLocalFactor b h v D e * orderMoment s (b + v) := by
    calc
      _ ≤ ∑ J : Subgroup (Equiv.Perm (Fin b)),
          fusionLocalFactor b h v D e * ((Nat.card J : ℝ) ^ s * Φ J) := by
        apply Finset.sum_le_sum
        intro J _
        have := mul_le_mul_of_nonneg_left (henvelope J)
          (show (0 : ℝ) ≤ (Nat.card J : ℝ) ^ s by positivity)
        linarith
      _ = fusionLocalFactor b h v D e *
          ∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * Φ J :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hmoment hf
  exact (mul_le_mul_of_nonneg_left hsum (weightedNormalizedPointing_nonneg s b h ha)).trans_eq
    (weightedDirectKernel_identity s b h v D a e _)

/-- The weighted form of `fusionPhysical_direct_bound`. -/
theorem fusionPhysical_direct_orderSum {h : ℕ}
    (U : Subgroup (Equiv.Perm (Fin (2 * h)))) (b : ℕ)
    (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop) (hP : FusionOrbitNatural U P) (s : ℕ)
    (v : {N : Subgroup U // N.Normal} → ℕ)
    (D e : {N : Subgroup U // N.Normal} → ℝ)
    (Φ : {N : Subgroup U // N.Normal} → Subgroup (Equiv.Perm (Fin b)) → ℝ)
    (hD : ∀ N, 0 ≤ D N)
    (henvelope : ∀ N J, fusionSurvivingEpiCount U P N J ≤
      fusionLocalFactor b h (v N) (D N) (e N) * Φ N J)
    (hmoment : ∀ N, (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * Φ N J) ≤
      orderMoment s (b + v N)) :
    (∑ᶠ K : FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P), (Nat.card K.1 : ℝ) ^ s) /
      weightedBenchmark s (b + 2 * h) ≤
      (Nat.card U : ℝ) ^ s * ∑ N : {N : Subgroup U // N.Normal},
        weightedDirectKernel s b h (v N) (D N)
          (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin (2 * h))))) : ℝ) (e N) *
          orderMomentRatio s (b + v N) := by
  let a : ℝ := Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin (2 * h)))))
  have ha : 0 < a := by
    dsimp [a]
    exact_mod_cast (Nat.card_pos (α := Subgroup.normalizer
      (U : Set (Equiv.Perm (Fin (2 * h))))))
  have hphysical := fusionPhysical_original_orderSum U P hP s
  have hfJ : Fintype.ofFinite (Subgroup (Equiv.Perm (Fin b))) =
      (inferInstance : Fintype (Subgroup (Equiv.Perm (Fin b)))) := Subsingleton.elim _ _
  have hfU : Fintype.ofFinite (Subgroup U) =
      (inferInstance : Fintype (Subgroup U)) := Subsingleton.elim _ _
  rw [hfJ, hfU] at hphysical
  have hn := div_le_div_of_nonneg_right hphysical (weightedBenchmark_pos s (b + 2 * h)).le
  have hnorm :
      (∑ᶠ K : FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P), (Nat.card K.1 : ℝ) ^ s) /
        weightedBenchmark s (b + 2 * h) ≤ (Nat.card U : ℝ) ^ s *
          ∑ N : {N : Subgroup U // N.Normal}, weightedNormalizedPointing s b h a *
            ∑ J : Subgroup (Equiv.Perm (Fin b)),
              (Nat.card J : ℝ) ^ s * fusionSurvivingEpiCount U P N J := by
    convert hn using 1
    simp only [Fintype.card_fin, Nat.add_comm (2 * h) b]
    rw [← Finset.mul_sum]
    unfold weightedNormalizedPointing
    simp only [a]
    ring
  apply hnorm.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum (fun N _ => weightedDirect_local_sum_le s b h (v N)
    (fusionSurvivingEpiCount U P N) (Φ N) (hD N) ha (henvelope N) (hmoment N))

/-- The weighted form of `fusionDirectKernel_cold_identity`. -/
theorem weightedDirectKernel_cold_identity (s b h r : ℕ) (hr : r ≤ h) (D a e : ℝ) :
    weightedDirectKernel s b h (2 * r) D a e =
      (((b + 2 * r).factorial : ℝ) / (b.factorial : ℝ)) *
        (2 : ℝ) ^ (-(((h - r : ℕ) : ℝ) / 4 - 2 * e) * ((2 * r : ℕ) : ℝ)) *
          weightedColdKernel s (b + 2 * r) (h - r) D a (32 * e) := by
  have hn : b + 2 * r + 2 * (h - r) = b + 2 * h := by omega
  have hm : ((b + 2 * r).factorial : ℝ) ≠ 0 := by positivity
  have he : ((((2 * h : ℕ) : ℝ) - ((2 * r : ℕ) : ℝ) - 16 * e) / 8 * (b : ℝ)) =
      -(((h - r : ℕ) : ℝ) / 4 - 2 * e) * ((2 * r : ℕ) : ℝ) +
        (((h - r : ℕ) : ℝ) / 4 - (32 * e) / 16) * ((b + 2 * r : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hr]
    ring
  unfold weightedDirectKernel weightedNormalizedPointing fusionLocalFactor
    weightedColdKernel weightedPointingRatio
  rw [hn, he, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have h1 := ne_of_gt (weightedBenchmark_pos s (b + 2 * h))
  have h2 := ne_of_gt (weightedBenchmark_pos s (b + 2 * r))
  field_simp

/-- The weighted form of `fusionDirectKernel_eventually`. -/
theorem weightedDirectKernel_eventually (s h r : ℕ) (hr : r ≤ h)
    {D a e : ℝ} (hD : 0 ≤ D) (ha : 0 < a) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℕ in atTop,
      weightedDirectKernel s b h (2 * r) D a e ≤ C * (2 : ℝ) ^ (-(e / 2) * (b : ℝ)) := by
  let A : ℝ := (2 : ℝ) ^ (-(((h - r : ℕ) : ℝ) / 4 - 2 * e) * ((2 * r : ℕ) : ℝ))
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨C, hC, hcold⟩ := weightedColdKernel_eventually s (h - r) hD ha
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
        weightedColdKernel s (b + 2 * r) (h - r) D a (32 * e) :=
      weightedDirectKernel_cold_identity s b h r hr D a e
    _ ≤ (((b + 2 * r : ℕ) : ℝ) ^ (2 * r)) * A *
        (C * (2 : ℝ) ^ (-e * ((b + 2 * r : ℕ) : ℝ))) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (fusion_factorial_ratio_le b (2 * r)) hA.le
      · exact hb
      · exact weightedColdKernel_nonneg _ _ _ hD ha
      · positivity
    _ ≤ (((b + 2 * r : ℕ) : ℝ) ^ (2 * r)) * A * (C * (2 : ℝ) ^ (-e * (b : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hshiftExp hC.le) (by positivity)
    _ = A * C * (((b + 2 * r : ℕ) : ℝ) ^ (2 * r) * (2 : ℝ) ^ (-e * (b : ℝ))) := by ring
    _ ≤ A * C * (((2 * r + 1 : ℕ) : ℝ) ^ (2 * r) * (2 : ℝ) ^ (-(e / 2) * (b : ℝ))) :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ ≤ _ := by
      have hp := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(e / 2) * (b : ℝ))
      nlinarith

/-- The weighted form of `fusionDirectKernel_shifted_finite_sum`. -/
theorem weightedDirectKernel_shifted_finite_sum (s : ℕ) {ι : Type*} [Fintype ι]
    (h r : ι → ℕ) (D a e : ι → ℝ) (hr : ∀ i, r i ≤ h i)
    (hD : ∀ i, 0 ≤ D i) (ha : ∀ i, 0 < a i) (he : ∀ i, 0 < e i) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ i, weightedDirectKernel s (n - 2 * h i) (h i) (2 * r i) (D i) (a i) (e i) ≤
        C * (2 : ℝ) ^ (-κ * (n : ℝ)) := by
  have hdecay := fusion_finite_shifted_decay
    (fun i b => weightedDirectKernel s b (h i) (2 * r i) (D i) (a i) (e i))
    (fun i => 2 * h i) 1 (fun i => ?_)
  · simpa only [pow_one] using hdecay
  · obtain ⟨C, hC, hbound⟩ :=
      weightedDirectKernel_eventually s (h i) (r i) (hr i) (hD i) (ha i) (he i)
    exact ⟨C, e i / 2, hC, div_pos (he i) (by norm_num),
      by simpa only [pow_one] using hbound⟩

end SymmetricSubgroupAsymptotics.OrderMoments

end
