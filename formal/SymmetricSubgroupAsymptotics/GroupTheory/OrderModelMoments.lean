module

public import SymmetricSubgroupAsymptotics.GroupTheory.OrderTransfer
public import SymmetricSubgroupAsymptotics.Counting.CriticalProfileStatistics

@[expose] public section

/-!
# The moments of the order in the model

In the model of `GroupTheory/OrderTransfer.lean`, `log₂` of the order is `t + dim W`, plus `log₂ 3`
in the sector with an orbit of length 3 at odd degree. Here `t = d8 + e8` is a function of the
profile, and `W` is an independent uniform subspace of `F_2^R`. This file computes the mean and the
second moment of `log₂` of the model order from the mean and variance of `t` (`kernelRankMean`,
`kernelRankVariance`) and of `dim W` (`R/2`, `dimensionVariance`). It also bounds
`dimensionVariance` by a constant (`dimensionVariance_le`).
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace SymmetricSubgroupAsymptotics

/-! ### The dimension of a uniform subspace -/

theorem gaussianCoefficient_symm_real (r k : ℕ) (hk : k ≤ r) :
    (binaryGaussianCoefficient r (r - k) : ℝ) = binaryGaussianCoefficient r k := by
  rw [binaryGaussianCoefficient_euler r (r - k) (Nat.sub_le r k),
    binaryGaussianCoefficient_euler r k hk, Nat.sub_sub_self hk, Nat.mul_comm (r - k) k,
    mul_comm (eulerPartialProduct (r - k))]

/-- The mean dimension of a uniform subspace of `F_2^r` is `r/2`. -/
theorem gaussianCoefficient_sum_mul_dim (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1), (binaryGaussianCoefficient r k : ℝ) * k =
      (r / 2 : ℝ) * binarySubspaceCount r := by
  have hrefl : ∑ k ∈ Finset.range (r + 1), (binaryGaussianCoefficient r (r + 1 - 1 - k) : ℝ) *
      ((r + 1 - 1 - k : ℕ) : ℝ) =
      ∑ k ∈ Finset.range (r + 1), (binaryGaussianCoefficient r k : ℝ) * k :=
    Finset.sum_range_reflect (fun k ↦ (binaryGaussianCoefficient r k : ℝ) * k) (r + 1)
  have h2 : ∑ k ∈ Finset.range (r + 1), (binaryGaussianCoefficient r k : ℝ) * k =
      ∑ k ∈ Finset.range (r + 1), (binaryGaussianCoefficient r k : ℝ) * ((r : ℝ) - k) := by
    rw [← hrefl]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show r + 1 - 1 - k = r - k by omega, gaussianCoefficient_symm_real r k hk',
      Nat.cast_sub hk']
  have h3 : ∑ k ∈ Finset.range (r + 1), (binaryGaussianCoefficient r k : ℝ) * k +
      ∑ k ∈ Finset.range (r + 1), (binaryGaussianCoefficient r k : ℝ) * ((r : ℝ) - k) =
      (r : ℝ) * binarySubspaceCount r := by
    rw [← Finset.sum_add_distrib, ← gaussianCoefficient_sum_real, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  linarith

/-- The variance of the dimension of a uniform subspace of `F_2^r`. -/
def dimensionVariance (r : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (r + 1), (binaryGaussianCoefficient r k : ℝ) * ((k : ℝ) - r / 2) ^ 2) /
    binarySubspaceCount r

theorem dimensionVariance_nonneg (r : ℕ) : 0 ≤ dimensionVariance r := by
  unfold dimensionVariance
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro k hk
  exact mul_nonneg (gaussianCoefficient_nonneg_real hk) (sq_nonneg _)

/-- The distance `|r - 2k|`. -/
def halfDistance (r k : ℕ) : ℕ := if 2 * k ≤ r then r - 2 * k else 2 * k - r

theorem halfDistance_sq (r k : ℕ) :
    ((k : ℝ) - r / 2) ^ 2 = (halfDistance r k : ℝ) ^ 2 / 4 := by
  unfold halfDistance
  split_ifs with h
  · rw [Nat.cast_sub h]
    push_cast
    ring
  · rw [Nat.cast_sub (by omega)]
    push_cast
    ring

private theorem exponent_gap_of_le (r k : ℕ) (h : 2 * k ≤ r) :
    k * (r - k) + (r - 2 * k) ≤ r / 2 * (r - r / 2) + 1 := by
  obtain ⟨a, ha⟩ : ∃ a, a = (r - 2 * k) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = r - 2 * k - (r - 2 * k) / 2 := ⟨_, rfl⟩
  have h1 : r - r / 2 = k + b := by omega
  have h2 : r / 2 = k + a := by omega
  have h3 : r - k = k + a + b := by omega
  have h4 : r - 2 * k = a + b := by omega
  have hab : a ≤ b := by omega
  have hb1 : b ≤ a + 1 := by omega
  rw [h1, h2, h3, h4]
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0
    have : b ≤ 1 := by omega
    nlinarith
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    nlinarith [Nat.zero_le (a' * b')]

/-- `k (r - k) + |r - 2k| ≤ ⌊r/2⌋ ⌈r/2⌉ + 1`. -/
theorem exponent_gap (r k : ℕ) (hk : k ≤ r) :
    k * (r - k) + halfDistance r k ≤ r / 2 * (r - r / 2) + 1 := by
  unfold halfDistance
  split_ifs with h
  · exact exponent_gap_of_le r k h
  · have h' := exponent_gap_of_le r (r - k) (by omega)
    rw [show r - (r - k) = k by omega, show r - 2 * (r - k) = 2 * k - r by omega,
      Nat.mul_comm] at h'
    exact h'

theorem halfDistance_sum_le (r : ℕ) {h : ℕ → ℝ} (h0 : ∀ d, 0 ≤ h d) (hs : Summable h) :
    ∑ k ∈ Finset.range (r + 1), h (halfDistance r k) ≤ 2 * ∑' d, h d := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (r + 1)) (fun k ↦ 2 * k ≤ r)]
  have h1 : ∑ k ∈ (Finset.range (r + 1)).filter (fun k ↦ 2 * k ≤ r), h (halfDistance r k) ≤
      ∑' d, h d := by
    have hc : ∑ k ∈ (Finset.range (r + 1)).filter (fun k ↦ 2 * k ≤ r), h (halfDistance r k) =
        ∑ k ∈ (Finset.range (r + 1)).filter (fun k ↦ 2 * k ≤ r), h (r - 2 * k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_filter] at hk
      simp only [halfDistance, if_pos hk.2]
    rw [hc, ← Finset.sum_image (g := fun k ↦ r - 2 * k) (f := h)]
    · exact hs.sum_le_tsum _ (fun i _ ↦ h0 i)
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hx hy
      simp only at hxy
      omega
  have h2 : ∑ k ∈ (Finset.range (r + 1)).filter (fun k ↦ ¬ 2 * k ≤ r), h (halfDistance r k) ≤
      ∑' d, h d := by
    have hc : ∑ k ∈ (Finset.range (r + 1)).filter (fun k ↦ ¬ 2 * k ≤ r), h (halfDistance r k) =
        ∑ k ∈ (Finset.range (r + 1)).filter (fun k ↦ ¬ 2 * k ≤ r), h (2 * k - r) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_filter] at hk
      simp only [halfDistance, if_neg hk.2]
    rw [hc, ← Finset.sum_image (g := fun k ↦ 2 * k - r) (f := h)]
    · exact hs.sum_le_tsum _ (fun i _ ↦ h0 i)
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hx hy
      simp only at hxy
      omega
  linarith

/-- The variance of the dimension of a uniform subspace of `F_2^r` is bounded. -/
theorem dimensionVariance_le : ∃ C : ℝ, ∀ r : ℕ, dimensionVariance r ≤ C := by
  have hs : Summable (fun d : ℕ ↦ (d : ℝ) ^ 2 * (1 / 2 : ℝ) ^ d) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num)
  obtain ⟨T, hT⟩ : ∃ T, T = ∑' d : ℕ, (d : ℝ) ^ 2 * (1 / 2 : ℝ) ^ d := ⟨_, rfl⟩
  have hφ := euler_positive
  refine ⟨T / eulerProduct ^ 2, fun r ↦ ?_⟩
  have hG : (0 : ℝ) < binarySubspaceCount r := by exact_mod_cast binarySubspaceCount_pos r
  set P : ℝ := (2 : ℝ) ^ (r / 2 * (r - r / 2)) with hP
  have hP0 : 0 < P := by positivity
  have hGlow : eulerProduct * P ≤ binarySubspaceCount r := by
    rw [← gaussianCoefficient_sum_real]
    refine (quadratic_le_binaryGaussianCoefficient r (r / 2) (Nat.div_le_self r 2)).trans ?_
    exact Finset.single_le_sum (f := fun k ↦ (binaryGaussianCoefficient r k : ℝ))
      (fun k hk ↦ gaussianCoefficient_nonneg_real hk) (Finset.mem_range.mpr (by omega))
  have hterm : ∀ k ∈ Finset.range (r + 1),
      (binaryGaussianCoefficient r k : ℝ) * ((k : ℝ) - r / 2) ^ 2 ≤
        eulerProduct⁻¹ * P / 2 *
          ((halfDistance r k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ halfDistance r k) := by
    intro k hk
    have hk' : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [halfDistance_sq]
    have h1 := binaryGaussianCoefficient_le_quadratic r k hk'
    have h2 : (2 : ℝ) ^ (k * (r - k)) ≤ 2 * P * (1 / 2 : ℝ) ^ halfDistance r k := by
      have hgap : (2 : ℝ) ^ (k * (r - k)) * 2 ^ halfDistance r k ≤ P * 2 := by
        rw [← pow_add, hP, ← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) (exponent_gap r k hk')
      have hd : (2 : ℝ) ^ halfDistance r k * (1 / 2 : ℝ) ^ halfDistance r k = 1 := by
        rw [← mul_pow]
        norm_num
      calc (2 : ℝ) ^ (k * (r - k)) =
            (2 : ℝ) ^ (k * (r - k)) * 2 ^ halfDistance r k * (1 / 2 : ℝ) ^ halfDistance r k := by
            rw [mul_assoc, hd, mul_one]
        _ ≤ P * 2 * (1 / 2 : ℝ) ^ halfDistance r k :=
            mul_le_mul_of_nonneg_right hgap (by positivity)
        _ = _ := by ring
    have hsq : (0 : ℝ) ≤ (halfDistance r k : ℝ) ^ 2 / 4 := by positivity
    calc (binaryGaussianCoefficient r k : ℝ) * ((halfDistance r k : ℝ) ^ 2 / 4) ≤
          eulerProduct⁻¹ * (2 : ℝ) ^ (k * (r - k)) * ((halfDistance r k : ℝ) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right h1 hsq
      _ ≤ eulerProduct⁻¹ * (2 * P * (1 / 2 : ℝ) ^ halfDistance r k) *
          ((halfDistance r k : ℝ) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hsq
      _ = _ := by ring
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hhalf := halfDistance_sum_le r (h := fun d ↦ (d : ℝ) ^ 2 * (1 / 2 : ℝ) ^ d)
    (fun d ↦ by positivity) hs
  rw [← hT] at hhalf
  have hnum : ∑ k ∈ Finset.range (r + 1),
      (binaryGaussianCoefficient r k : ℝ) * ((k : ℝ) - r / 2) ^ 2 ≤
      eulerProduct⁻¹ * P * T := by
    refine hsum.trans ?_
    calc eulerProduct⁻¹ * P / 2 * ∑ k ∈ Finset.range (r + 1),
          ((halfDistance r k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ halfDistance r k) ≤
          eulerProduct⁻¹ * P / 2 * (2 * T) :=
          mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = _ := by ring
  unfold dimensionVariance
  rw [div_le_iff₀ hG]
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact tsum_nonneg (fun d ↦ by positivity)
  calc _ ≤ eulerProduct⁻¹ * P * T := hnum
    _ = T / eulerProduct ^ 2 * (eulerProduct * P) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hGlow (by positivity)

/-! ### Sums over the dimension and over the profiles -/

theorem gaussian_sum_linear (R : ℕ) (u : ℝ) :
    ∑ j ∈ Finset.range (R + 1), (binaryGaussianCoefficient R j : ℝ) * (u + j) =
      binarySubspaceCount R * (u + R / 2) := by
  have h := gaussianCoefficient_sum_mul_dim R
  have hG := gaussianCoefficient_sum_real R
  have key : ∀ j : ℕ, (binaryGaussianCoefficient R j : ℝ) * (u + j) =
      u * (binaryGaussianCoefficient R j : ℝ) + (binaryGaussianCoefficient R j : ℝ) * j := by
    intro j
    ring
  rw [Finset.sum_congr rfl (fun j _ ↦ key j), Finset.sum_add_distrib, ← Finset.mul_sum, h, hG]
  ring

theorem gaussian_sum_sq (R : ℕ) (u : ℝ) :
    ∑ j ∈ Finset.range (R + 1), (binaryGaussianCoefficient R j : ℝ) * (u + j) ^ 2 =
      binarySubspaceCount R * ((u + R / 2) ^ 2 + dimensionVariance R) := by
  have h := gaussianCoefficient_sum_mul_dim R
  have hG := gaussianCoefficient_sum_real R
  have hG0 : (binarySubspaceCount R : ℝ) ≠ 0 := by
    exact_mod_cast (binarySubspaceCount_pos R).ne'
  have hD : (binarySubspaceCount R : ℝ) * dimensionVariance R =
      ∑ j ∈ Finset.range (R + 1), (binaryGaussianCoefficient R j : ℝ) * ((j : ℝ) - R / 2) ^ 2 := by
    unfold dimensionVariance
    field_simp
    apply Finset.sum_congr rfl
    intro x _
    ring
  have key : ∀ j : ℕ, (binaryGaussianCoefficient R j : ℝ) * (u + j) ^ 2 =
      (u + R / 2) ^ 2 * (binaryGaussianCoefficient R j : ℝ) +
        2 * (u + R / 2) * ((binaryGaussianCoefficient R j : ℝ) * j) -
        2 * (u + R / 2) * (R / 2) * (binaryGaussianCoefficient R j : ℝ) +
        (binaryGaussianCoefficient R j : ℝ) * ((j : ℝ) - R / 2) ^ 2 := by
    intro j
    ring
  rw [Finset.sum_congr rfl (fun j _ ↦ key j), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h, hG, ← hD]
  ring

theorem profile_sum_linear (k : ℕ) (x : ℝ) :
    ∑ p ∈ criticalProfiles k, (p.weight : ℝ) * (x + p.kernelRank) =
      criticalCoefficient k * (x + kernelRankMean k) := by
  have hc : (criticalCoefficient k : ℝ) ≠ 0 := by
    exact_mod_cast (criticalCoefficient_pos k).ne'
  have hE : (criticalCoefficient k : ℝ) * kernelRankMean k =
      ∑ p ∈ criticalProfiles k, (p.weight : ℝ) * p.kernelRank := by
    unfold kernelRankMean profileSum
    field_simp
  have key : ∀ p : CriticalProfile, (p.weight : ℝ) * (x + p.kernelRank) =
      x * (p.weight : ℝ) + (p.weight : ℝ) * p.kernelRank := by
    intro p
    ring
  rw [Finset.sum_congr rfl (fun p _ ↦ key p), Finset.sum_add_distrib, ← Finset.mul_sum,
    profileWeight_sum_real, ← hE]
  ring

theorem profile_sum_sq (k : ℕ) (x : ℝ) :
    ∑ p ∈ criticalProfiles k, (p.weight : ℝ) * (x + p.kernelRank) ^ 2 =
      criticalCoefficient k * ((x + kernelRankMean k) ^ 2 + kernelRankVariance k) := by
  have hc : (criticalCoefficient k : ℝ) ≠ 0 := by
    exact_mod_cast (criticalCoefficient_pos k).ne'
  have hV : (criticalCoefficient k : ℝ) * kernelRankVariance k =
      ∑ p ∈ criticalProfiles k, (p.weight : ℝ) * ((p.kernelRank : ℝ) - kernelRankMean k) ^ 2 := by
    unfold kernelRankVariance profileSum
    field_simp
  have h0 := profile_sum_linear k (-kernelRankMean k)
  rw [neg_add_cancel, mul_zero] at h0
  have key : ∀ p : CriticalProfile, (p.weight : ℝ) * (x + p.kernelRank) ^ 2 =
      (x + kernelRankMean k) ^ 2 * (p.weight : ℝ) +
        2 * (x + kernelRankMean k) * ((p.weight : ℝ) * (-kernelRankMean k + p.kernelRank)) +
        (p.weight : ℝ) * ((p.kernelRank : ℝ) - kernelRankMean k) ^ 2 := by
    intro p
    ring
  rw [Finset.sum_congr rfl (fun p _ ↦ key p), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, profileWeight_sum_real, h0, ← hV]
  ring

theorem profileGaussian_sum_linear (k R : ℕ) (σ : ℝ) :
    ∑ p ∈ criticalProfiles k, (p.weight : ℝ) * ∑ j ∈ Finset.range (R + 1),
        (binaryGaussianCoefficient R j : ℝ) * (σ + p.kernelRank + j) =
      criticalCoefficient k * binarySubspaceCount R * (σ + R / 2 + kernelRankMean k) := by
  have key : ∀ p : CriticalProfile, (p.weight : ℝ) * ∑ j ∈ Finset.range (R + 1),
      (binaryGaussianCoefficient R j : ℝ) * (σ + p.kernelRank + j) =
      binarySubspaceCount R * ((p.weight : ℝ) * ((σ + R / 2) + p.kernelRank)) := by
    intro p
    rw [gaussian_sum_linear]
    ring
  rw [Finset.sum_congr rfl (fun p _ ↦ key p), ← Finset.mul_sum, profile_sum_linear]
  ring

theorem profileGaussian_sum_sq (k R : ℕ) (σ : ℝ) :
    ∑ p ∈ criticalProfiles k, (p.weight : ℝ) * ∑ j ∈ Finset.range (R + 1),
        (binaryGaussianCoefficient R j : ℝ) * (σ + p.kernelRank + j) ^ 2 =
      criticalCoefficient k * binarySubspaceCount R *
        ((σ + R / 2 + kernelRankMean k) ^ 2 + kernelRankVariance k + dimensionVariance R) := by
  have key : ∀ p : CriticalProfile, (p.weight : ℝ) * ∑ j ∈ Finset.range (R + 1),
      (binaryGaussianCoefficient R j : ℝ) * (σ + p.kernelRank + j) ^ 2 =
      binarySubspaceCount R * ((p.weight : ℝ) * ((σ + R / 2) + p.kernelRank) ^ 2) +
        binarySubspaceCount R * dimensionVariance R * (p.weight : ℝ) := by
    intro p
    rw [gaussian_sum_sq]
    ring
  rw [Finset.sum_congr rfl (fun p _ ↦ key p), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, profile_sum_sq, profileWeight_sum_real]
  ring

/-! ### The model moments of `log₂` of the order -/

theorem logb_two_pow_cast (m : ℕ) : Real.logb 2 ((2 ^ m : ℕ) : ℝ) = m := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

theorem logb_three_mul_two_pow_cast (m : ℕ) :
    Real.logb 2 ((3 * 2 ^ m : ℕ) : ℝ) = Real.logb 2 3 + m := by
  have h : ((3 * 2 ^ m : ℕ) : ℝ) = 3 * (2 : ℝ) ^ m := by push_cast; ring
  rw [h, Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one]

private theorem profileGaussian_congr (k R : ℕ) (f g : CriticalProfile → ℕ → ℝ)
    (h : ∀ p j, f p j = g p j) :
    ∑ p ∈ criticalProfiles k, (p.weight : ℝ) * ∑ j ∈ Finset.range (R + 1),
        (binaryGaussianCoefficient R j : ℝ) * f p j =
      ∑ p ∈ criticalProfiles k, (p.weight : ℝ) * ∑ j ∈ Finset.range (R + 1),
        (binaryGaussianCoefficient R j : ℝ) * g p j := by
  simp only [h]

/-- The model mean of `log₂` of the order at degree `2R`. -/
theorem evenOrderModelMean_logb (R : ℕ) :
    evenOrderModelMean R (fun M ↦ Real.logb 2 M) = R / 2 + kernelRankMean R := by
  have hc : (0 : ℝ) < criticalCoefficient R := by exact_mod_cast criticalCoefficient_pos R
  have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
  unfold evenOrderModelMean
  rw [profileGaussian_congr R R _ (fun p j ↦ 0 + (p.kernelRank : ℝ) + j)
    (fun p j ↦ by beta_reduce; rw [logb_two_pow_cast]; push_cast; ring),
    profileGaussian_sum_linear, mul_div_cancel_left₀ _ (by positivity)]
  ring

/-- The model second moment of `log₂` of the order about `a`, at degree `2R`. -/
theorem evenOrderModelMean_logb_sq (R : ℕ) (a : ℝ) :
    evenOrderModelMean R (fun M ↦ (Real.logb 2 M - a) ^ 2) =
      (R / 2 + kernelRankMean R - a) ^ 2 + kernelRankVariance R + dimensionVariance R := by
  have hc : (0 : ℝ) < criticalCoefficient R := by exact_mod_cast criticalCoefficient_pos R
  have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
  unfold evenOrderModelMean
  rw [profileGaussian_congr R R _ (fun p j ↦ (-a + (p.kernelRank : ℝ) + j) ^ 2)
    (fun p j ↦ by beta_reduce; rw [logb_two_pow_cast]; push_cast; ring),
    profileGaussian_sum_sq, mul_div_cancel_left₀ _ (by positivity)]
  ring

/-- The model mean of `log₂` of the order at degree `2R + 1`. -/
theorem oddOrderModelMean_logb (R : ℕ) :
    oddOrderModelMean R (fun M ↦ Real.logb 2 M) =
      ((criticalCoefficient R : ℝ) * (R / 2 + kernelRankMean R) +
        (criticalCoefficient (R - 1) : ℝ) * (Real.logb 2 3 + R / 2 + kernelRankMean (R - 1)) / 6) /
        ((criticalCoefficient R : ℝ) + criticalCoefficient (R - 1) / 6) := by
  have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
  unfold oddOrderModelMean
  rw [profileGaussian_congr R R _ (fun p j ↦ 0 + (p.kernelRank : ℝ) + j)
    (fun p j ↦ by beta_reduce; rw [logb_two_pow_cast]; push_cast; ring),
    profileGaussian_congr (R - 1) R _ (fun p j ↦ Real.logb 2 3 + (p.kernelRank : ℝ) + j)
    (fun p j ↦ by beta_reduce; rw [logb_three_mul_two_pow_cast]; push_cast; ring),
    profileGaussian_sum_linear, profileGaussian_sum_linear]
  field_simp
  ring

/-- The model second moment of `log₂` of the order about `a`, at degree `2R + 1`. -/
theorem oddOrderModelMean_logb_sq (R : ℕ) (a : ℝ) :
    oddOrderModelMean R (fun M ↦ (Real.logb 2 M - a) ^ 2) =
      ((criticalCoefficient R : ℝ) * ((R / 2 + kernelRankMean R - a) ^ 2 +
          kernelRankVariance R + dimensionVariance R) +
        (criticalCoefficient (R - 1) : ℝ) * ((Real.logb 2 3 + R / 2 + kernelRankMean (R - 1) - a) ^ 2 +
          kernelRankVariance (R - 1) + dimensionVariance R) / 6) /
        ((criticalCoefficient R : ℝ) + criticalCoefficient (R - 1) / 6) := by
  have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
  unfold oddOrderModelMean
  rw [profileGaussian_congr R R _ (fun p j ↦ (-a + (p.kernelRank : ℝ) + j) ^ 2)
    (fun p j ↦ by beta_reduce; rw [logb_two_pow_cast]; push_cast; ring),
    profileGaussian_congr (R - 1) R _
      (fun p j ↦ (Real.logb 2 3 - a + (p.kernelRank : ℝ) + j) ^ 2)
    (fun p j ↦ by beta_reduce; rw [logb_three_mul_two_pow_cast]; push_cast; ring),
    profileGaussian_sum_sq, profileGaussian_sum_sq]
  field_simp
  ring

end SymmetricSubgroupAsymptotics

end
