module

public import SymmetricSubgroupAsymptotics.GroupTheory.CriticalOrderSums
public import SymmetricSubgroupAsymptotics.GroupTheory.AlmostAllSubgroupsCritical
public import SymmetricSubgroupAsymptotics.Counting.PerturbedQuartic

@[expose] public section

/-!
# The order of a random subgroup and its model

Let `n = 2R` or `n = 2R + 1`. In the model of a random subgroup of `S_n`, a profile `p` is chosen
with probability proportional to its weight, and a subspace `W` of `F_2^R` uniformly and
independently. For even `n`, the model order is `2^{t + dim W}`, where `t = d8 + e8`. For odd `n`,
the profile has rank `R` with probability proportional to `c_R`, and rank `R - 1`, with an orbit
of length 3, with probability proportional to `c_{R-1}/6`. In the second case the model order is
`3 · 2^{t + dim W}`. `evenOrderModelMean R g` and `oddOrderModelMean R g` are the means of
`g` of the model order.

If T1 holds, then for every function `g` with `|g| ≤ B` on `[1, n!]`, the mean of `g(|H|)` over
the subgroups `H` of `S_n` is the model mean up to `O(B 2^{-cn})`
(`even_orderMean_transfer_of_T1`, `odd_orderMean_transfer_of_T1`).
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators Classical
open Filter

namespace SymmetricSubgroupAsymptotics

/-- The mean of `g` of the model order at degree `2R`. -/
def evenOrderModelMean (R : ℕ) (g : ℕ → ℝ) : ℝ :=
  (∑ p ∈ criticalProfiles R, (p.weight : ℝ) * ∑ j ∈ Finset.range (R + 1),
      (binaryGaussianCoefficient R j : ℝ) * g (2 ^ (p.kernelRank + j))) /
    ((criticalCoefficient R : ℝ) * binarySubspaceCount R)

/-- The mean of `g` of the model order at degree `2R + 1`. -/
def oddOrderModelMean (R : ℕ) (g : ℕ → ℝ) : ℝ :=
  (∑ p ∈ criticalProfiles R, (p.weight : ℝ) * ∑ j ∈ Finset.range (R + 1),
      (binaryGaussianCoefficient R j : ℝ) * g (2 ^ (p.kernelRank + j)) +
    (∑ p ∈ criticalProfiles (R - 1), (p.weight : ℝ) * ∑ j ∈ Finset.range (R + 1),
      (binaryGaussianCoefficient R j : ℝ) * g (3 * 2 ^ (p.kernelRank + j))) / 6) /
    (((criticalCoefficient R : ℝ) + criticalCoefficient (R - 1) / 6) * binarySubspaceCount R)

/-! ### Weighted sums -/

theorem gaussianCoefficient_sum_real (R : ℕ) :
    ∑ j ∈ Finset.range (R + 1), (binaryGaussianCoefficient R j : ℝ) = binarySubspaceCount R := by
  have h := binarySubspaceCount_eq_gaussianSum R
  unfold binaryGaussianSum at h
  exact_mod_cast h.symm

theorem gaussianCoefficient_nonneg_real {R j : ℕ} (hj : j ∈ Finset.range (R + 1)) :
    0 ≤ (binaryGaussianCoefficient R j : ℝ) := by
  have := binaryGaussianCoefficient_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  exact_mod_cast this.le

theorem profileWeight_sum_real (k : ℕ) :
    ∑ p ∈ criticalProfiles k, (p.weight : ℝ) = criticalCoefficient k := by
  have h := criticalProfileSum_eq_criticalCoefficient k
  unfold criticalProfileSum at h
  exact_mod_cast h

theorem profileWeight_nonneg_real (p : CriticalProfile) : (0 : ℝ) ≤ p.weight := by
  exact_mod_cast p.weight_pos.le

theorem profileGaussian_sum_abs_le (k R : ℕ) (x : CriticalProfile → ℕ → ℝ) (B : ℝ)
    (hx : ∀ p ∈ criticalProfiles k, ∀ j ∈ Finset.range (R + 1), |x p j| ≤ B) :
    |∑ p ∈ criticalProfiles k, (p.weight : ℝ) * ∑ j ∈ Finset.range (R + 1),
        (binaryGaussianCoefficient R j : ℝ) * x p j| ≤
      B * criticalCoefficient k * binarySubspaceCount R := by
  calc _ ≤ ∑ p ∈ criticalProfiles k, |(p.weight : ℝ) * ∑ j ∈ Finset.range (R + 1),
        (binaryGaussianCoefficient R j : ℝ) * x p j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ criticalProfiles k, (p.weight : ℝ) * (B * binarySubspaceCount R) := by
        apply Finset.sum_le_sum
        intro p hp
        have hw := profileWeight_nonneg_real p
        rw [abs_mul, abs_of_nonneg hw]
        apply mul_le_mul_of_nonneg_left _ hw
        calc _ ≤ ∑ j ∈ Finset.range (R + 1), |(binaryGaussianCoefficient R j : ℝ) * x p j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range (R + 1), (binaryGaussianCoefficient R j : ℝ) * B := by
              apply Finset.sum_le_sum
              intro j hj
              rw [abs_mul, abs_of_nonneg (gaussianCoefficient_nonneg_real hj)]
              exact mul_le_mul_of_nonneg_left (hx p hp j hj) (gaussianCoefficient_nonneg_real hj)
          _ = B * binarySubspaceCount R := by
              rw [← Finset.sum_mul, gaussianCoefficient_sum_real]
              ring
    _ = _ := by
        rw [← Finset.sum_mul, profileWeight_sum_real]
        ring

/-- The model orders at degree `2R` are at most `(2R)!`. -/
theorem two_pow_kernelRank_le_factorial {R : ℕ} {p : CriticalProfile}
    (hp : p ∈ criticalProfiles R) {j : ℕ} (hj : j ∈ Finset.range (R + 1)) :
    2 ^ (p.kernelRank + j) ≤ (2 * R).factorial := by
  have hr : p.rank = R := (mem_criticalProfiles R p).mp hp
  have hj' : j ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  calc 2 ^ (p.kernelRank + j) ≤ 2 ^ (p.rank + p.kernelRank) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = Nat.card (∀ x : CriticalProfileOccurrence p, CriticalOccurrenceGroup p x) :=
        (criticalOccurrenceProduct_card p).symm
    _ ≤ (2 * p.rank).factorial := criticalOccurrenceProduct_card_le p
    _ = _ := by rw [hr]

/-- The model orders with an orbit of length 3 at degree `2R + 1` are at most `(2R + 1)!`. -/
theorem three_mul_two_pow_kernelRank_le_factorial {R : ℕ} (hR : 0 < R) {p : CriticalProfile}
    (hp : p ∈ criticalProfiles (R - 1)) {j : ℕ} (hj : j ∈ Finset.range (R + 1)) :
    3 * 2 ^ (p.kernelRank + j) ≤ (2 * R + 1).factorial := by
  have hp' : p.addC2 ∈ criticalProfiles R := by
    rw [mem_criticalProfiles, CriticalProfile.addC2_rank, (mem_criticalProfiles _ p).mp hp]
    omega
  have h := two_pow_kernelRank_le_factorial hp' hj
  have hk : p.addC2.kernelRank = p.kernelRank := rfl
  rw [hk] at h
  calc 3 * 2 ^ (p.kernelRank + j) ≤ (2 * R + 1) * (2 * R).factorial :=
        Nat.mul_le_mul (by omega) h
    _ = (2 * R + 1).factorial := (Nat.factorial_succ (2 * R)).symm

theorem evenOrderModelMean_abs_le (R : ℕ) (g : ℕ → ℝ) (B : ℝ)
    (hB : ∀ M : ℕ, 1 ≤ M → M ≤ (2 * R).factorial → |g M| ≤ B) :
    |evenOrderModelMean R g| ≤ B := by
  unfold evenOrderModelMean
  have hc : (0 : ℝ) < criticalCoefficient R := by exact_mod_cast criticalCoefficient_pos R
  have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
  rw [abs_div, abs_of_pos (mul_pos hc hG), div_le_iff₀ (mul_pos hc hG)]
  have h := profileGaussian_sum_abs_le R R (fun p j ↦ g (2 ^ (p.kernelRank + j))) B
    (fun p hp j hj ↦ hB _ Nat.one_le_two_pow (two_pow_kernelRank_le_factorial hp hj))
  linarith

theorem oddOrderModelMean_abs_le (R : ℕ) (hR : 0 < R) (g : ℕ → ℝ) (B : ℝ)
    (hB : ∀ M : ℕ, 1 ≤ M → M ≤ (2 * R + 1).factorial → |g M| ≤ B) :
    |oddOrderModelMean R g| ≤ B := by
  unfold oddOrderModelMean
  have hc : (0 : ℝ) < criticalCoefficient R := by exact_mod_cast criticalCoefficient_pos R
  have hc' : (0 : ℝ) < criticalCoefficient (R - 1) := by
    exact_mod_cast criticalCoefficient_pos (R - 1)
  have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
  have hD : (0 : ℝ) < ((criticalCoefficient R : ℝ) + criticalCoefficient (R - 1) / 6) *
      binarySubspaceCount R := by positivity
  rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
  have hfac : (2 * R).factorial ≤ (2 * R + 1).factorial :=
    Nat.factorial_le (by omega)
  have h1 := profileGaussian_sum_abs_le R R (fun p j ↦ g (2 ^ (p.kernelRank + j))) B
    (fun p hp j hj ↦ hB _ Nat.one_le_two_pow ((two_pow_kernelRank_le_factorial hp hj).trans hfac))
  have h2 := profileGaussian_sum_abs_le (R - 1) R (fun p j ↦ g (3 * 2 ^ (p.kernelRank + j))) B
    (fun p hp j hj ↦ hB _ (by have := @Nat.one_le_two_pow (p.kernelRank + j); omega)
      (three_mul_two_pow_kernelRank_le_factorial hR hp hj))
  have habs := abs_add_le
    (∑ p ∈ criticalProfiles R, (p.weight : ℝ) * ∑ j ∈ Finset.range (R + 1),
      (binaryGaussianCoefficient R j : ℝ) * g (2 ^ (p.kernelRank + j)))
    ((∑ p ∈ criticalProfiles (R - 1), (p.weight : ℝ) * ∑ j ∈ Finset.range (R + 1),
      (binaryGaussianCoefficient R j : ℝ) * g (3 * 2 ^ (p.kernelRank + j))) / 6)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at habs
  nlinarith

/-! ### The model sums of one profile and of a sector -/

/-- The model sums of one profile, with the relative errors of the canonical and noncanonical
model subgroups. -/
theorem criticalModel_orderSum_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ p : CriticalProfile, N ≤ p.rank → ∀ (g : ℕ → ℝ) (B : ℝ),
      (∀ M : ℕ, 1 ≤ M → M ≤ (2 * p.rank).factorial → |g M| ≤ B) →
      |(∑ᶠ K : CriticalModelSubgroups p, g (Nat.card K.1)) -
          ∑ k ∈ Finset.range (p.rank + 1),
            (binaryGaussianCoefficient p.rank k : ℝ) * g (2 ^ (p.kernelRank + k))| ≤
        B * binarySubspaceCount p.rank * C *
          ((p.rank : ℝ) * (2 : ℝ) ^ (-(p.rank : ℝ) / 2) +
            (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) := by
  obtain ⟨C, hC, N, -, hcan⟩ := criticalCanonicalModelSubgroups_relative_error
  set E : ℝ := exceptionalGaussianConstant / eulerProduct with hE
  have hE0 : 0 < E := div_pos exceptionalGaussianConstant_pos euler_positive
  refine ⟨C + E, by positivity, N, fun p hp g B hB ↦ ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1 le_rfl (Nat.factorial_pos _))
  have h := criticalModel_orderSum_error p g B hB
  have hG : (0 : ℝ) < binarySubspaceCount p.rank := by
    exact_mod_cast binarySubspaceCount_pos p.rank
  have hGs : (binaryGaussianSum p.rank : ℝ) = binarySubspaceCount p.rank := by
    exact_mod_cast (binarySubspaceCount_eq_gaussianSum p.rank).symm
  have hnc := criticalNoncanonicalModelSubgroups_card_le p
  rw [hGs] at hnc
  have hc := hcan p hp
  have hdef : (binarySubspaceCount p.rank : ℝ) - Nat.card (CriticalCanonicalModelSubgroups p) ≤
      C * p.rank * (2 : ℝ) ^ (-(p.rank : ℝ) / 2) * binarySubspaceCount p.rank := by
    have h1 := (abs_le.mp hc).1
    have h2 : (Nat.card (CriticalCanonicalModelSubgroups p) : ℝ) / binarySubspaceCount p.rank *
        binarySubspaceCount p.rank = Nat.card (CriticalCanonicalModelSubgroups p) := by
      field_simp
    nlinarith
  have hx : 0 ≤ (p.rank : ℝ) * (2 : ℝ) ^ (-(p.rank : ℝ) / 2) := by positivity
  have hy : 0 ≤ (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)) := by positivity
  refine h.trans ?_
  have hsum : (Nat.card (CriticalNoncanonicalModelSubgroups p) : ℝ) +
      ((binarySubspaceCount p.rank : ℝ) - Nat.card (CriticalCanonicalModelSubgroups p)) ≤
      binarySubspaceCount p.rank * (C + E) *
        ((p.rank : ℝ) * (2 : ℝ) ^ (-(p.rank : ℝ) / 2) +
          (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) := by
    nlinarith [mul_nonneg hG.le (mul_nonneg hE0.le hx), mul_nonneg hG.le (mul_nonneg hC.le hy)]
  calc _ ≤ B * (binarySubspaceCount p.rank * (C + E) *
        ((p.rank : ℝ) * (2 : ℝ) ^ (-(p.rank : ℝ) / 2) +
          (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)))) :=
        mul_le_mul_of_nonneg_left hsum hB0
    _ = _ := by ring

/-- The model sums of a sector of profiles of rank `k`, each sent to a profile of rank `R` with
the same `t`. -/
theorem criticalSector_orderSum_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ (k R : ℕ), N ≤ R → ∀ f : CriticalProfile → CriticalProfile,
      (∀ p ∈ criticalProfiles k, (f p).rank = R ∧ (f p).kernelRank = p.kernelRank ∧
        (2 : ℝ) ^ (-(((f p).c2 : ℝ) / 2 + (f p).v4 + (f p).e8)) ≤
          (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) →
      ∀ (g : ℕ → ℝ) (B : ℝ), (∀ M : ℕ, 1 ≤ M → M ≤ (2 * R).factorial → |g M| ≤ B) →
      |∑ p ∈ criticalProfiles k, (p.weight : ℝ) *
            (∑ᶠ K : CriticalModelSubgroups (f p), g (Nat.card K.1)) -
          ∑ p ∈ criticalProfiles k, (p.weight : ℝ) * ∑ j ∈ Finset.range (R + 1),
            (binaryGaussianCoefficient R j : ℝ) * g (2 ^ (p.kernelRank + j))| ≤
        B * binarySubspaceCount R * C *
          ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2) * criticalCoefficient k +
            perturbedProfileCoefficient k) := by
  obtain ⟨C, hC, N, h⟩ := criticalModel_orderSum_bound
  refine ⟨C, hC, N, fun k R hR f hf g B hB ↦ ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1 le_rfl (Nat.factorial_pos _))
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ p ∈ criticalProfiles k, |(p.weight : ℝ) *
        (∑ᶠ K : CriticalModelSubgroups (f p), g (Nat.card K.1)) -
          (p.weight : ℝ) * ∑ j ∈ Finset.range (R + 1),
            (binaryGaussianCoefficient R j : ℝ) * g (2 ^ (p.kernelRank + j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ criticalProfiles k, (p.weight : ℝ) * (B * binarySubspaceCount R * C *
          ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2) +
            (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)))) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hr, ht, hgap⟩ := hf p hp
        have hw := profileWeight_nonneg_real p
        rw [← mul_sub, abs_mul, abs_of_nonneg hw]
        apply mul_le_mul_of_nonneg_left _ hw
        have hp' := h (f p) (by rw [hr]; exact hR) g B (by rw [hr]; exact hB)
        rw [hr, ht] at hp'
        refine hp'.trans ?_
        have hBG : 0 ≤ B * binarySubspaceCount R * C := by positivity
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hgap) hBG
    _ = _ := by
        unfold perturbedProfileCoefficient
        rw [← profileWeight_sum_real, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring

/-! ### Splitting off the noncritical subgroups -/

theorem finsum_abs_le_card {α : Type*} [Finite α] (f : α → ℝ) (B : ℝ) (h : ∀ x, |f x| ≤ B) :
    |∑ᶠ x, f x| ≤ B * Nat.card α := by
  haveI : Fintype α := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm,
    ← nsmul_eq_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ (fun x _ ↦ h x))

def evenCriticalEquiv (R : ℕ) :
    {H : Subgroup (Equiv.Perm (Fin (2 * R))) // IsCriticalSubgroup (2 * R) H} ≃
      EvenCriticalSubgroups R where
  toFun H := ⟨H.1, by
    obtain ⟨J, hJ⟩ := (isCriticalSubgroup_even_iff R H.1).mp H.2
    rw [← hJ]
    exact J.2⟩
  invFun J := ⟨J.1, (isCriticalSubgroup_even_iff R J.1).mpr ⟨J, rfl⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def oddCriticalEquiv (R : ℕ) :
    {H : Subgroup (Equiv.Perm (Fin (2 * R + 1))) // IsCriticalSubgroup (2 * R + 1) H} ≃
      OddCriticalSubgroups R where
  toFun H := ⟨H.1, by
    obtain ⟨J, hJ⟩ := (isCriticalSubgroup_odd_iff R H.1).mp H.2
    rw [← hJ]
    exact J.2⟩
  invFun J := ⟨J.1, (isCriticalSubgroup_odd_iff R J.1).mpr ⟨J, rfl⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finsum_subgroup_split {n : ℕ} {C : Type*} [Finite C]
    (e : {H : Subgroup (Equiv.Perm (Fin n)) // IsCriticalSubgroup n H} ≃ C)
    (v : C → Subgroup (Equiv.Perm (Fin n))) (hv : ∀ H, v (e H) = H.1)
    (f : Subgroup (Equiv.Perm (Fin n)) → ℝ) :
    ∑ᶠ H, f H = ∑ᶠ H : C, f (v H) +
      ∑ᶠ H : {H : Subgroup (Equiv.Perm (Fin n)) // ¬ IsCriticalSubgroup n H}, f H.1 := by
  haveI : Fintype (Subgroup (Equiv.Perm (Fin n))) := Fintype.ofFinite _
  haveI : Fintype C := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Fintype.sum_subtype_add_sum_subtype (IsCriticalSubgroup n) f]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun H ↦ by rw [hv])

/-! ### The transfer -/

/-- The algebra of the transfer: if `A` is `L μ` up to `B (e₁ s + e₂ L)`, `|μ| ≤ B` and
`s/L` is `1` up to `e₃ ≤ 1/2`, then `A/s` is `μ` up to `B (e₁ + 2e₂ + 2e₃)`. -/
theorem transfer_algebra {A s L μ B e₁ e₂ e₃ : ℝ} (hs : 0 < s) (hL : 0 < L) (hB : 0 ≤ B)
    (he₂ : 0 ≤ e₂) (he₃ : e₃ ≤ 1 / 2) (hμ : |μ| ≤ B)
    (hA : |A - L * μ| ≤ B * e₁ * s + B * e₂ * L) (hT : |s / L - 1| ≤ e₃) :
    |A / s - μ| ≤ B * (e₁ + 2 * e₂ + 2 * e₃) := by
  have hsL : L ≤ 2 * s := by
    have := (abs_le.mp hT).1
    have h2 : s / L * L = s := by field_simp
    nlinarith
  have hid : A / s - μ = (A - L * μ) / s + μ * (L / s) * (1 - s / L) := by
    field_simp
    ring
  rw [hid]
  have h1 : |(A - L * μ) / s| ≤ B * e₁ + 2 * B * e₂ := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    nlinarith [mul_nonneg hB he₂]
  have hLs : L / s ≤ 2 := by rw [div_le_iff₀ hs]; linarith
  have h2 : |μ * (L / s) * (1 - s / L)| ≤ B * 2 * e₃ := by
    rw [abs_mul, abs_mul, abs_of_pos (div_pos hL hs), abs_sub_comm]
    have he₃0 : 0 ≤ e₃ := (abs_nonneg _).trans hT
    exact mul_le_mul (mul_le_mul hμ hLs (div_pos hL hs).le hB) hT (abs_nonneg _) (by positivity)
  have h3 := abs_add_le ((A - L * μ) / s) (μ * (L / s) * (1 - s / L))
  linarith

private theorem eventually_small {c K : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K * (2 : ℝ) ^ (-c * (n : ℝ)) ≤ 1 / 2 := by
  have hq0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-c) := by positivity
  have hq1 : (2 : ℝ) ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hlim : Tendsto (fun n : ℕ ↦ K * ((2 : ℝ) ^ (-c)) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul K
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hpow : (2 : ℝ) ^ (-c * (n : ℝ)) = ((2 : ℝ) ^ (-c)) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [hpow]
  exact (hN n hn).le

private theorem two_rpow_mono {a b x : ℝ} (hx : 0 ≤ x) (hab : a ≤ b) :
    (2 : ℝ) ^ (-b * x) ≤ (2 : ℝ) ^ (-a * x) :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)

/-- If T1 holds, the mean of `g(|H|)` over the subgroups `H` of `S_{2R}` is the model mean up to
`O(B 2^{-cR})`, for every `g` with `|g| ≤ B` on `[1, (2R)!]`. -/
theorem even_orderMean_transfer_of_T1 (hT1 : T1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R → ∀ (g : ℕ → ℝ) (B : ℝ),
      (∀ M : ℕ, 1 ≤ M → M ≤ (2 * R).factorial → |g M| ≤ B) →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin (2 * R))), g (Nat.card H)) / subgroupCount (2 * R) -
          evenOrderModelMean R g| ≤ K * B * (2 : ℝ) ^ (-c * R) := by
  obtain ⟨c1, K1, hc1, hK1, N1, hnon⟩ := noncriticalSubgroupCount_le_of_T1 hT1
  obtain ⟨cT, KT, hcT, hKT, NT, -, hT⟩ := hT1
  obtain ⟨C, hC, NS, hsector⟩ := criticalSector_orderSum_bound
  obtain ⟨NP, hNP, hpert⟩ := perturbedProfileCoefficient_ratio_exponential
  obtain ⟨NL, hNL⟩ := eventually_atTop.mp
    (eventually_rank_mul_exponential_le (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨Nh, hNh⟩ := eventually_small (K := KT) (by positivity : 0 < 2 * cT)
  set c : ℝ := min (min (2 * c1) (2 * cT)) (1 / 32) with hcdef
  have hc0 : 0 < c := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hc1' : c ≤ 2 * c1 := (min_le_left _ _).trans (min_le_left _ _)
  have hcT' : c ≤ 2 * cT := (min_le_left _ _).trans (min_le_right _ _)
  have hc32 : c ≤ 1 / 32 := min_le_right _ _
  refine ⟨c, K1 + 2 * C * (1 + 256 * Real.pi) + 2 * KT, hc0, by positivity,
    max (max NT N1) (max (max NS NP) (max NL Nh)), fun R hR g B hB ↦ ?_⟩
  have hRT : NT ≤ 2 * R := by omega
  have hR1 : N1 ≤ 2 * R := by omega
  have hRS : NS ≤ R := by omega
  have hRP : NP ≤ R := by omega
  have hRL : NL ≤ R := by omega
  have hRh : Nh ≤ R := by omega
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1 le_rfl (Nat.factorial_pos _))
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hcast : ((2 * R : ℕ) : ℝ) = 2 * (R : ℝ) := by push_cast; ring
  -- the quantities
  set s : ℝ := (subgroupCount (2 * R) : ℝ) with hs
  set L : ℝ := exactBenchmark (2 * R) with hLdef
  set μ := evenOrderModelMean R g with hμ
  have hs0 : 0 < s :=
    Nat.cast_pos.mpr (show 0 < subgroupCount (2 * R) from Nat.card_pos)
  have hcR : (0 : ℝ) < criticalCoefficient R := by exact_mod_cast criticalCoefficient_pos R
  have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
  have hfac : (0 : ℝ) < (2 * R).factorial := by exact_mod_cast Nat.factorial_pos _
  have hL : L = ((2 * R).factorial : ℝ) * binarySubspaceCount R * criticalCoefficient R :=
    exactBenchmark_two_mul R
  have hL0 : 0 < L := by rw [hL]; positivity
  -- the sum over all subgroups
  have hsplit := finsum_subgroup_split (evenCriticalEquiv R) (fun H ↦ H.1) (fun _ ↦ rfl)
    (fun H ↦ g (Nat.card H))
  have hcrit := evenCritical_orderSum R g
  have hS := hsector R R hRS id (fun p hp ↦ ⟨(mem_criticalProfiles R p).mp hp, rfl, le_rfl⟩) g B hB
  simp only [id] at hS
  have hnc : |∑ᶠ H : {H : Subgroup (Equiv.Perm (Fin (2 * R))) //
      ¬ IsCriticalSubgroup (2 * R) H}, g (Nat.card H.1)| ≤ B * (K1 * (2 : ℝ) ^ (-c1 * (2 * R)) * s) := by
    refine (finsum_abs_le_card _ B (fun H ↦ hB _ Nat.card_pos ?_)).trans ?_
    · calc Nat.card H.1 ≤ Nat.card (Equiv.Perm (Fin (2 * R))) := Subgroup.card_le_card_group _
        _ = _ := by rw [Nat.card_perm, Nat.card_fin]
    · have := hnon (2 * R) hR1
      rw [hcast] at this
      exact mul_le_mul_of_nonneg_left this hB0
  have hmain : L * μ = ((2 * R).factorial : ℝ) * ∑ p ∈ criticalProfiles R, (p.weight : ℝ) *
      ∑ j ∈ Finset.range (R + 1), (binaryGaussianCoefficient R j : ℝ) *
        g (2 ^ (p.kernelRank + j)) := by
    rw [hμ, evenOrderModelMean, hL]
    field_simp
  have hcritsum : ∑ᶠ H : EvenCriticalSubgroups R, g (Nat.card H.1) =
      ((2 * R).factorial : ℝ) * ∑ p ∈ criticalProfiles R, (p.weight : ℝ) *
        ∑ᶠ K : CriticalModelSubgroups p, g (Nat.card K.1) := by
    rw [hcrit, Finset.sum_coe_sort (criticalProfiles R)
      (fun p ↦ (p.weight : ℝ) * ∑ᶠ K : CriticalModelSubgroups p, g (Nat.card K.1))]
  have hrank := hNL R hRL
  have hpertR := hpert R hRP
  have hrank' : (R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2) ≤ (2 : ℝ) ^ (-(1 / 4) * (R : ℝ)) := by
    convert hrank using 2 <;> ring
  have hpert' : perturbedProfileCoefficient R / criticalCoefficient R ≤
      256 * Real.pi * (2 : ℝ) ^ (-(1 / 32) * (R : ℝ)) := by
    convert hpertR using 2; ring
  set e₂ : ℝ := C * ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2) +
    perturbedProfileCoefficient R / criticalCoefficient R) with he₂
  have he₂0 : 0 ≤ e₂ := by
    have := perturbedProfileCoefficient_nonneg R
    positivity
  have hA : |(∑ᶠ H : Subgroup (Equiv.Perm (Fin (2 * R))), g (Nat.card H)) - L * μ| ≤
      B * (K1 * (2 : ℝ) ^ (-c1 * (2 * R))) * s + B * e₂ * L := by
    rw [hsplit, hcritsum, hmain]
    have hid : ((2 * R).factorial : ℝ) * ∑ p ∈ criticalProfiles R, (p.weight : ℝ) *
          ∑ᶠ K : CriticalModelSubgroups p, g (Nat.card K.1) +
        ∑ᶠ H : {H : Subgroup (Equiv.Perm (Fin (2 * R))) // ¬ IsCriticalSubgroup (2 * R) H},
          g (Nat.card H.1) -
        ((2 * R).factorial : ℝ) * ∑ p ∈ criticalProfiles R, (p.weight : ℝ) *
          ∑ j ∈ Finset.range (R + 1), (binaryGaussianCoefficient R j : ℝ) *
            g (2 ^ (p.kernelRank + j)) =
        ((2 * R).factorial : ℝ) * (∑ p ∈ criticalProfiles R, (p.weight : ℝ) *
          ∑ᶠ K : CriticalModelSubgroups p, g (Nat.card K.1) -
          ∑ p ∈ criticalProfiles R, (p.weight : ℝ) *
          ∑ j ∈ Finset.range (R + 1), (binaryGaussianCoefficient R j : ℝ) *
            g (2 ^ (p.kernelRank + j))) +
        ∑ᶠ H : {H : Subgroup (Equiv.Perm (Fin (2 * R))) // ¬ IsCriticalSubgroup (2 * R) H},
          g (Nat.card H.1) := by ring
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hfac]
    have h1 : ((2 * R).factorial : ℝ) * (B * binarySubspaceCount R * C *
        ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2) * criticalCoefficient R +
          perturbedProfileCoefficient R)) = B * e₂ * L := by
      rw [he₂, hL]
      field_simp
    have h2 := mul_le_mul_of_nonneg_left hS hfac.le
    rw [h1] at h2
    linarith
  have hTR := hT (2 * R) hRT
  rw [← hs, ← hLdef] at hTR
  have hsmall : KT * (2 : ℝ) ^ (-(2 * cT) * R) ≤ 1 / 2 := hNh R hRh
  have hTR' : |s / L - 1| ≤ KT * (2 : ℝ) ^ (-(2 * cT) * R) := by
    refine hTR.trans (le_of_eq ?_)
    rw [hcast]
    ring_nf
  have hμB : |μ| ≤ B := evenOrderModelMean_abs_le R g B hB
  have hmainineq := transfer_algebra hs0 hL0 hB0 he₂0 hsmall hμB hA hTR'
  refine hmainineq.trans ?_
  -- the exponential bounds
  have hx1 : (2 : ℝ) ^ (-c1 * (2 * R)) ≤ (2 : ℝ) ^ (-c * R) := by
    rw [show -c1 * (2 * (R : ℝ)) = -(2 * c1) * R by ring]
    exact two_rpow_mono hR0 hc1'
  have hx2 : (2 : ℝ) ^ (-(2 * cT) * R) ≤ (2 : ℝ) ^ (-c * R) := two_rpow_mono hR0 hcT'
  have hx3 : (2 : ℝ) ^ (-(1 / 32) * (R : ℝ)) ≤ (2 : ℝ) ^ (-c * R) := two_rpow_mono hR0 hc32
  have hx4 : (2 : ℝ) ^ (-(1 / 4) * (R : ℝ)) ≤ (2 : ℝ) ^ (-c * R) :=
    two_rpow_mono hR0 (hc32.trans (by norm_num))
  have he2b : e₂ ≤ C * (1 + 256 * Real.pi) * (2 : ℝ) ^ (-c * R) := by
    rw [he₂]
    have := add_le_add (hrank'.trans hx4) (hpert'.trans (mul_le_mul_of_nonneg_left hx3
      (by positivity)))
    nlinarith
  have hpos : 0 ≤ (2 : ℝ) ^ (-c * R) := by positivity
  calc B * (K1 * (2 : ℝ) ^ (-c1 * (2 * R)) + 2 * e₂ + 2 * (KT * (2 : ℝ) ^ (-(2 * cT) * R)))
      ≤ B * (K1 * (2 : ℝ) ^ (-c * R) + 2 * (C * (1 + 256 * Real.pi) * (2 : ℝ) ^ (-c * R)) +
          2 * (KT * (2 : ℝ) ^ (-c * R))) := by
        apply mul_le_mul_of_nonneg_left _ hB0
        have := mul_le_mul_of_nonneg_left hx1 hK1.le
        have := mul_le_mul_of_nonneg_left hx2 hKT.le
        linarith
    _ = _ := by ring

theorem odd_exponent_le {a c R : ℝ} (ha : 0 < a) (hc : c ≤ 2 * a) (hR : 0 ≤ R) :
    -a * (2 * R + 1) ≤ -c * R := by
  nlinarith

theorem odd_sector_error_le {F x c c' a b : ℝ} (hF : 0 ≤ F) (hc : 0 < c) (hc' : 0 < c')
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    F * (x * c + a * c) + F * (x * c' + b * c') / 6 ≤ F * (x + a + b) * (c + c' / 6) := by
  have key : F * (x + a + b) * (c + c' / 6) - (F * (x * c + a * c) + F * (x * c' + b * c') / 6) =
      F * (a * c') / 6 + F * (b * c) := by ring
  have h : 0 ≤ F * (a * c') / 6 + F * (b * c) :=
    add_nonneg (div_nonneg (mul_nonneg hF (mul_nonneg ha hc'.le)) (by norm_num))
      (mul_nonneg hF (mul_nonneg hb hc.le))
  linarith

theorem addC2_gap_le (p : CriticalProfile) :
    (2 : ℝ) ^ (-((p.addC2.c2 : ℝ) / 2 + p.addC2.v4 + p.addC2.e8)) ≤
      (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)) := by
  show (2 : ℝ) ^ (-(((p.c2 + 1 : ℕ) : ℝ) / 2 + p.v4 + p.e8)) ≤ _
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith

/-- If T1 holds, the mean of `g(|H|)` over the subgroups `H` of `S_{2R+1}` is the model mean up
to `O(B 2^{-cR})`, for every `g` with `|g| ≤ B` on `[1, (2R+1)!]`. -/
theorem odd_orderMean_transfer_of_T1 (hT1 : T1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R → ∀ (g : ℕ → ℝ) (B : ℝ),
      (∀ M : ℕ, 1 ≤ M → M ≤ (2 * R + 1).factorial → |g M| ≤ B) →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin (2 * R + 1))), g (Nat.card H)) /
            subgroupCount (2 * R + 1) - oddOrderModelMean R g| ≤
        K * B * (2 : ℝ) ^ (-c * R) := by
  obtain ⟨c1, K1, hc1, hK1, N1, hnon⟩ := noncriticalSubgroupCount_le_of_T1 hT1
  obtain ⟨cT, KT, hcT, hKT, NT, -, hT⟩ := hT1
  obtain ⟨C, hC, NS, hsector⟩ := criticalSector_orderSum_bound
  obtain ⟨NP, hNP, hpert⟩ := perturbedProfileCoefficient_ratio_exponential
  obtain ⟨NL, hNL⟩ := eventually_atTop.mp
    (eventually_rank_mul_exponential_le (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨Nh, hNh⟩ := eventually_small (K := KT) (by positivity : 0 < 2 * cT)
  set c : ℝ := min (min (2 * c1) (2 * cT)) (1 / 32) with hcdef
  have hc0 : 0 < c := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hc1' : c ≤ 2 * c1 := (min_le_left _ _).trans (min_le_left _ _)
  have hcT' : c ≤ 2 * cT := (min_le_left _ _).trans (min_le_right _ _)
  have hc32 : c ≤ 1 / 32 := min_le_right _ _
  refine ⟨c, K1 + 2 * C * (1 + 768 * Real.pi) + 2 * KT, hc0, by positivity,
    max (max NT N1) (max (max NS (NP + 1)) (max NL Nh)), fun R hR g B hB ↦ ?_⟩
  have hRT : NT ≤ 2 * R + 1 := by omega
  have hR1 : N1 ≤ 2 * R + 1 := by omega
  have hRS : NS ≤ R := by omega
  have hRP : NP ≤ R := by omega
  have hRP' : NP ≤ R - 1 := by omega
  have hRL : NL ≤ R := by omega
  have hRh : Nh ≤ R := by omega
  have hRpos : 0 < R := by omega
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1 le_rfl (Nat.factorial_pos _))
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hcast : ((2 * R + 1 : ℕ) : ℝ) = 2 * (R : ℝ) + 1 := by push_cast; ring
  -- the quantities
  set s : ℝ := (subgroupCount (2 * R + 1) : ℝ) with hs
  set L : ℝ := exactBenchmark (2 * R + 1) with hLdef
  set μ := oddOrderModelMean R g with hμ
  have hs0 : 0 < s :=
    Nat.cast_pos.mpr (show 0 < subgroupCount (2 * R + 1) from Nat.card_pos)
  have hcR : (0 : ℝ) < criticalCoefficient R := by exact_mod_cast criticalCoefficient_pos R
  have hcR' : (0 : ℝ) < criticalCoefficient (R - 1) := by
    exact_mod_cast criticalCoefficient_pos (R - 1)
  have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
  have hfac : (0 : ℝ) < (2 * R + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hL : L = ((2 * R + 1).factorial : ℝ) * binarySubspaceCount R *
      (criticalCoefficient R + criticalCoefficient (R - 1) / 6) :=
    exactBenchmark_two_mul_add_one R hRpos
  have hL0 : 0 < L := by rw [hL]; positivity
  -- the bounds on `g`
  have hfacle : (2 * R).factorial ≤ (2 * R + 1).factorial := Nat.factorial_le (by omega)
  have hB1 : ∀ M : ℕ, 1 ≤ M → M ≤ (2 * R).factorial → |g M| ≤ B :=
    fun M h1 h2 ↦ hB M h1 (h2.trans hfacle)
  have hB3 : ∀ M : ℕ, 1 ≤ M → M ≤ (2 * R).factorial → |(fun M ↦ g (3 * M)) M| ≤ B := by
    intro M h1 h2
    apply hB _ (by omega)
    calc 3 * M ≤ (2 * R + 1) * (2 * R).factorial := Nat.mul_le_mul (by omega) h2
      _ = (2 * R + 1).factorial := (Nat.factorial_succ (2 * R)).symm
  -- the sum over all subgroups
  have hsplit := finsum_subgroup_split (oddCriticalEquiv R) (fun H ↦ H.1) (fun _ ↦ rfl)
    (fun H ↦ g (Nat.card H))
  have hcrit := oddCritical_orderSum R hRpos g
  have hS1 := hsector R R hRS id
    (fun p hp ↦ ⟨(mem_criticalProfiles R p).mp hp, rfl, le_rfl⟩) g B hB1
  simp only [id] at hS1
  have hS2 := hsector (R - 1) R hRS CriticalProfile.addC2
    (fun p hp ↦ ⟨by rw [CriticalProfile.addC2_rank, (mem_criticalProfiles _ p).mp hp]; omega,
      rfl, addC2_gap_le p⟩) (fun M ↦ g (3 * M)) B hB3
  beta_reduce at hS2
  have hnc : |∑ᶠ H : {H : Subgroup (Equiv.Perm (Fin (2 * R + 1))) //
      ¬ IsCriticalSubgroup (2 * R + 1) H}, g (Nat.card H.1)| ≤
      B * (K1 * (2 : ℝ) ^ (-c1 * (2 * R + 1))) * s := by
    refine (finsum_abs_le_card _ B (fun H ↦ hB _ Nat.card_pos ?_)).trans ?_
    · calc Nat.card H.1 ≤ Nat.card (Equiv.Perm (Fin (2 * R + 1))) :=
            Subgroup.card_le_card_group _
        _ = _ := by rw [Nat.card_perm, Nat.card_fin]
    · have := hnon (2 * R + 1) hR1
      rw [hcast] at this
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left this hB0
  obtain ⟨S1, hS1def⟩ : ∃ S : ℝ, S = ∑ p ∈ criticalProfiles R, (p.weight : ℝ) *
      ∑ j ∈ Finset.range (R + 1), (binaryGaussianCoefficient R j : ℝ) *
        g (2 ^ (p.kernelRank + j)) := ⟨_, rfl⟩
  obtain ⟨S2, hS2def⟩ : ∃ S : ℝ, S = ∑ p ∈ criticalProfiles (R - 1), (p.weight : ℝ) *
      ∑ j ∈ Finset.range (R + 1), (binaryGaussianCoefficient R j : ℝ) *
        g (3 * 2 ^ (p.kernelRank + j)) := ⟨_, rfl⟩
  obtain ⟨X1, hX1def⟩ : ∃ X : ℝ, X = ∑ p ∈ criticalProfiles R, (p.weight : ℝ) *
      ∑ᶠ K : CriticalModelSubgroups p, g (Nat.card K.1) := ⟨_, rfl⟩
  obtain ⟨X2, hX2def⟩ : ∃ X : ℝ, X = ∑ p ∈ criticalProfiles (R - 1), (p.weight : ℝ) *
      ∑ᶠ K : CriticalModelSubgroups p.addC2, g (3 * Nat.card K.1) := ⟨_, rfl⟩
  rw [← hX1def, ← hS1def] at hS1
  rw [← hX2def, ← hS2def] at hS2
  have hmain : L * μ = ((2 * R + 1).factorial : ℝ) * (S1 + S2 / 6) := by
    rw [hμ, oddOrderModelMean, hL, ← hS1def, ← hS2def]
    field_simp
  have hcritsum : ∑ᶠ H : OddCriticalSubgroups R, g (Nat.card H.1) =
      ((2 * R + 1).factorial : ℝ) * (X1 + X2 / 6) := by
    rw [hcrit, Finset.sum_coe_sort (criticalProfiles R)
      (fun p ↦ (p.weight : ℝ) * ∑ᶠ K : CriticalModelSubgroups p, g (Nat.card K.1)),
      Finset.sum_coe_sort (criticalProfiles (R - 1))
      (fun p ↦ (p.weight : ℝ) * ∑ᶠ K : CriticalModelSubgroups p.addC2, g (3 * Nat.card K.1)),
      hX1def, hX2def]
  -- the error terms
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2) := ⟨_, rfl⟩
  rw [← hx] at hS1 hS2
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = perturbedProfileCoefficient R / criticalCoefficient R :=
    ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ,
      b = perturbedProfileCoefficient (R - 1) / criticalCoefficient (R - 1) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have ha0 : 0 ≤ a := by rw [ha]; exact div_nonneg (perturbedProfileCoefficient_nonneg R) hcR.le
  have hb0 : 0 ≤ b := by
    rw [hb]; exact div_nonneg (perturbedProfileCoefficient_nonneg (R - 1)) hcR'.le
  obtain ⟨e₂, he₂⟩ : ∃ e : ℝ, e = C * (x + a + b) := ⟨_, rfl⟩
  have he₂0 : 0 ≤ e₂ := by rw [he₂]; positivity
  have hpa : perturbedProfileCoefficient R = a * criticalCoefficient R := by
    rw [ha]; exact (div_mul_cancel₀ _ hcR.ne').symm
  have hpb : perturbedProfileCoefficient (R - 1) = b * criticalCoefficient (R - 1) := by
    rw [hb]; exact (div_mul_cancel₀ _ hcR'.ne').symm
  have hA : |(∑ᶠ H : Subgroup (Equiv.Perm (Fin (2 * R + 1))), g (Nat.card H)) - L * μ| ≤
      B * (K1 * (2 : ℝ) ^ (-c1 * (2 * R + 1))) * s + B * e₂ * L := by
    rw [hsplit, hcritsum, hmain]
    have hid : ((2 * R + 1).factorial : ℝ) * (X1 + X2 / 6) +
        ∑ᶠ H : {H : Subgroup (Equiv.Perm (Fin (2 * R + 1))) //
          ¬ IsCriticalSubgroup (2 * R + 1) H}, g (Nat.card H.1) -
        ((2 * R + 1).factorial : ℝ) * (S1 + S2 / 6) =
        ((2 * R + 1).factorial : ℝ) * ((X1 - S1) + (X2 - S2) / 6) +
        ∑ᶠ H : {H : Subgroup (Equiv.Perm (Fin (2 * R + 1))) //
          ¬ IsCriticalSubgroup (2 * R + 1) H}, g (Nat.card H.1) := by ring
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hfac]
    have hX : |(X1 - S1) + (X2 - S2) / 6| ≤ |X1 - S1| + |X2 - S2| / 6 := by
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hF : 0 ≤ ((2 * R + 1).factorial : ℝ) * (B * binarySubspaceCount R * C) := by positivity
    have halg := odd_sector_error_le (x := x) hF hcR hcR' ha0 hb0
    have h1 : ((2 * R + 1).factorial : ℝ) * (|X1 - S1| + |X2 - S2| / 6) ≤
        ((2 * R + 1).factorial : ℝ) * (B * binarySubspaceCount R * C *
          (x * criticalCoefficient R + perturbedProfileCoefficient R) +
          B * binarySubspaceCount R * C *
          (x * criticalCoefficient (R - 1) + perturbedProfileCoefficient (R - 1)) / 6) := by
      apply mul_le_mul_of_nonneg_left _ hfac.le
      have := div_le_div_of_nonneg_right hS2 (by norm_num : (0 : ℝ) ≤ 6)
      linarith
    have h2 : ((2 * R + 1).factorial : ℝ) * (B * binarySubspaceCount R * C *
          (x * criticalCoefficient R + perturbedProfileCoefficient R) +
          B * binarySubspaceCount R * C *
          (x * criticalCoefficient (R - 1) + perturbedProfileCoefficient (R - 1)) / 6) ≤
        B * e₂ * L := by
      rw [hpa, hpb, he₂, hL]
      calc _ = ((2 * R + 1).factorial : ℝ) * (B * binarySubspaceCount R * C) *
            (x * criticalCoefficient R + a * criticalCoefficient R) +
          ((2 * R + 1).factorial : ℝ) * (B * binarySubspaceCount R * C) *
            (x * criticalCoefficient (R - 1) + b * criticalCoefficient (R - 1)) / 6 := by ring
        _ ≤ ((2 * R + 1).factorial : ℝ) * (B * binarySubspaceCount R * C) * (x + a + b) *
            (criticalCoefficient R + criticalCoefficient (R - 1) / 6) := halg
        _ = _ := by ring
    have h3 := mul_le_mul_of_nonneg_left hX hfac.le
    linarith
  have hTR := hT (2 * R + 1) hRT
  rw [← hs, ← hLdef, hcast] at hTR
  have hsmall : KT * (2 : ℝ) ^ (-(2 * cT) * R) ≤ 1 / 2 := hNh R hRh
  have hTR' : |s / L - 1| ≤ KT * (2 : ℝ) ^ (-(2 * cT) * R) := by
    refine hTR.trans (mul_le_mul_of_nonneg_left ?_ hKT.le)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (odd_exponent_le hcT le_rfl hR0)
  have hμB : |μ| ≤ B := oddOrderModelMean_abs_le R hRpos g B hB
  have hmainineq := transfer_algebra hs0 hL0 hB0 he₂0 hsmall hμB hA hTR'
  refine hmainineq.trans ?_
  -- the exponential bounds
  have hx1 : (2 : ℝ) ^ (-c1 * (2 * R + 1)) ≤ (2 : ℝ) ^ (-c * R) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (odd_exponent_le hc1 hc1' hR0)
  have hx2 : (2 : ℝ) ^ (-(2 * cT) * R) ≤ (2 : ℝ) ^ (-c * R) := two_rpow_mono hR0 hcT'
  have hx3 : (2 : ℝ) ^ (-(1 / 32) * (R : ℝ)) ≤ (2 : ℝ) ^ (-c * R) := two_rpow_mono hR0 hc32
  have hx4 : (2 : ℝ) ^ (-(1 / 4) * (R : ℝ)) ≤ (2 : ℝ) ^ (-c * R) :=
    two_rpow_mono hR0 (hc32.trans (by norm_num))
  have hrank' : x ≤ (2 : ℝ) ^ (-(1 / 4) * (R : ℝ)) := by
    rw [hx]
    convert hNL R hRL using 2 <;> ring
  have hpertR : a ≤ 256 * Real.pi * (2 : ℝ) ^ (-(1 / 32) * (R : ℝ)) := by
    rw [ha]
    convert hpert R hRP using 2; ring
  have hpertR' : b ≤ 2 * (256 * Real.pi) * (2 : ℝ) ^ (-(1 / 32) * (R : ℝ)) := by
    rw [hb]
    refine (hpert (R - 1) hRP').trans ?_
    have hRc : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [hRc]
    have hle : (2 : ℝ) ^ (-((R : ℝ) - 1) / 32) ≤ 2 * (2 : ℝ) ^ (-(1 / 32) * (R : ℝ)) := by
      calc (2 : ℝ) ^ (-((R : ℝ) - 1) / 32) ≤ (2 : ℝ) ^ (1 + -(1 / 32) * (R : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 * (2 : ℝ) ^ (-(1 / 32) * (R : ℝ)) := by
            rw [Real.rpow_add (by norm_num), Real.rpow_one]
    have hπ : 0 ≤ 256 * Real.pi := by positivity
    calc 256 * Real.pi * (2 : ℝ) ^ (-((R : ℝ) - 1) / 32) ≤
          256 * Real.pi * (2 * (2 : ℝ) ^ (-(1 / 32) * (R : ℝ))) :=
          mul_le_mul_of_nonneg_left hle hπ
      _ = _ := by ring
  have he2b : e₂ ≤ C * (1 + 768 * Real.pi) * (2 : ℝ) ^ (-c * R) := by
    rw [he₂]
    have hπ : 0 ≤ Real.pi := Real.pi_pos.le
    have h1 := hrank'.trans hx4
    have h2 := hpertR.trans (mul_le_mul_of_nonneg_left hx3 (by positivity))
    have h3 := hpertR'.trans (mul_le_mul_of_nonneg_left hx3 (by positivity))
    have hsum : x + a + b ≤ (1 + 768 * Real.pi) * (2 : ℝ) ^ (-c * R) := by
      linarith
    calc C * (x + a + b) ≤ C * ((1 + 768 * Real.pi) * (2 : ℝ) ^ (-c * R)) :=
          mul_le_mul_of_nonneg_left hsum hC.le
      _ = _ := by ring
  calc B * (K1 * (2 : ℝ) ^ (-c1 * (2 * R + 1)) + 2 * e₂ + 2 * (KT * (2 : ℝ) ^ (-(2 * cT) * R)))
      ≤ B * (K1 * (2 : ℝ) ^ (-c * R) + 2 * (C * (1 + 768 * Real.pi) * (2 : ℝ) ^ (-c * R)) +
          2 * (KT * (2 : ℝ) ^ (-c * R))) := by
        apply mul_le_mul_of_nonneg_left _ hB0
        have := mul_le_mul_of_nonneg_left hx1 hK1.le
        have := mul_le_mul_of_nonneg_left hx2 hKT.le
        linarith
    _ = _ := by ring

end SymmetricSubgroupAsymptotics

end
