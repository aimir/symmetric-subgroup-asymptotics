module

public import SymmetricSubgroupAsymptotics.OrderMoments.CriticalModelOrderSum
public import SymmetricSubgroupAsymptotics.OrderMoments.CriticalProfileOrderRatio
public import SymmetricSubgroupAsymptotics.OrderMoments.OrderMomentAssembly
public import SymmetricSubgroupAsymptotics.Markers.EvenCriticalLiteral
public import SymmetricSubgroupAsymptotics.GroupTheory.InvariantTransfer
public import SymmetricSubgroupAsymptotics.GroupTheory.WeightedCounting

@[expose] public section

/-!
# The even critical subgroups weighted by their order

The critical subgroups of `S_{2R}` weighted by `|H|^s` sum to `(2R)!` times the profile sum of
the model sums. Each model sum is `2^{st} G_R(s)` up to the canonical error
`O(R² 2^{-R/2})` and the noncanonical factor `2^{-(c2/2 + v4 + e8)}`
(`criticalModelOrderSum_relative_error`). The profile weights with the order factor sum to the
weighted critical coefficient, and the noncanonical factor costs `O(2^{-3R/16})`
(`perturbedOrderCoefficient_le`). So the critical order moment is the weighted benchmark up to
a factor `1 + O(2^{-3R/16})` (`evenCriticalOrderMoment_relative_error`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-- A sum over a subtype is a sum over any type that maps bijectively onto it. -/
theorem finsum_subtype_eq_of_iff {α T : Type*} {p : α → Prop} (val : T → α)
    (hinj : Function.Injective val) (h : ∀ a, p a ↔ ∃ t, val t = a) (f : α → ℝ) :
    ∑ᶠ a : {a // p a}, f a.1 = ∑ᶠ t : T, f (val t) := by
  let e : T ≃ {a // p a} := Equiv.ofBijective (fun t => ⟨val t, (h _).mpr ⟨t, rfl⟩⟩)
    ⟨fun t u htu => hinj (congrArg Subtype.val htu), fun a => by
      obtain ⟨t, ht⟩ := (h a.1).mp a.2
      exact ⟨t, Subtype.ext ht⟩⟩
  exact (finsum_comp_equiv e (f := fun a : {a // p a} => f a.1)).symm

/-- The critical order moment at an even degree is the sum over the even critical family. -/
theorem criticalOrderMoment_even (s R : ℕ) :
    criticalOrderMoment s (2 * R) =
      ∑ᶠ J : EvenCriticalSubgroups R, (Nat.card J.1 : ℝ) ^ s :=
  finsum_subtype_eq_of_iff Subtype.val Subtype.val_injective (isCriticalSubgroup_even_iff R)
    (fun H => (Nat.card H : ℝ) ^ s)

/-- The even critical subgroups weighted by `|H|^s`. -/
theorem evenCritical_orderSum (s R : ℕ) :
    ∑ᶠ H : EvenCriticalSubgroups R, (Nat.card H.1 : ℝ) ^ s =
      ((2 * R).factorial : ℝ) * ∑ p : criticalProfiles R, (p.1.weight : ℝ) *
        ∑ᶠ K : CriticalModelSubgroups p.1, (Nat.card K.1 : ℝ) ^ s :=
  evenCritical_invariantSum R (orderWeight_isGroupInvariant s)

theorem weightedBenchmark_even (s R : ℕ) :
    weightedBenchmark s (2 * R) = ((2 * R).factorial : ℝ) * (weightedGaussianSum s R : ℝ) *
      orderProfileCoefficient s R := by
  rw [orderProfileCoefficient_eq]
  unfold weightedBenchmark weightedParityCoefficient halfDegree parity
  simp

/-- `R² 2^{-R/2} ≤ 512 · 2^{-3R/16}`. -/
theorem sq_mul_two_rpow_le (R : ℝ) (hR : 0 ≤ R) :
    R ^ 2 * (2 : ℝ) ^ (-R / 2) ≤ 512 * (2 : ℝ) ^ (-(3 * R) / 16) := by
  have hlog := Real.log_two_gt_d9
  have hx : 0 ≤ R * Real.log 2 / 8 := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have h8 : (2 : ℝ) ^ (R / 8) = Real.exp (R * Real.log 2 / 8) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have hR2 : R ^ 2 ≤ 512 * (2 : ℝ) ^ (R / 8) := by
    rw [h8]
    have hl : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith
    have hsq : R ^ 2 / 512 ≤ (R * Real.log 2 / 8) ^ 2 / 2 := by
      have : (R / 2) ^ 2 ≤ (R * Real.log 2) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        nlinarith
      nlinarith
    have : 0 ≤ R * Real.log 2 / 8 := hx
    nlinarith
  calc
    R ^ 2 * (2 : ℝ) ^ (-R / 2) ≤ 512 * (2 : ℝ) ^ (R / 8) * (2 : ℝ) ^ (-R / 2) :=
      mul_le_mul_of_nonneg_right hR2 (by positivity)
    _ = 512 * (2 : ℝ) ^ (-(3 * R) / 8) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 2
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith

/-- One sector of rank-`k` profiles. If every model sum `M p` is `2^{st} G` up to a common
error `δ` and the noncanonical factor, the weighted sum is `G` times the profile coefficient
up to `δ + O(2^{-3k/16})`. -/
theorem profileSector_relative_error (s k : ℕ) (M : CriticalProfile → ℝ) {G δ Ap : ℝ}
    (hG : 0 < G)
    (hpert : ∀ r : ℕ, perturbedOrderCoefficient s r ≤
      Ap * (2 : ℝ) ^ (-(3 * (r : ℝ)) / 16) * orderProfileCoefficient s r)
    (herror : ∀ p ∈ criticalProfiles k,
      |M p / (2 : ℝ) ^ (s * p.kernelRank) / G - 1| ≤
        δ + noncanonicalOrderConstant s * (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) :
    |(∑ p : criticalProfiles k, (p.1.weight : ℝ) * M p.1) /
        (G * orderProfileCoefficient s k) - 1| ≤
      δ + noncanonicalOrderConstant s * Ap * (2 : ℝ) ^ (-(3 * (k : ℝ)) / 16) := by
  have hν := noncanonicalOrderConstant_pos s
  set W : ℝ := orderProfileCoefficient s k
  have hW : 0 < W := by
    show 0 < orderProfileCoefficient s k
    rw [orderProfileCoefficient_eq]
    exact_mod_cast weightedCriticalCoefficient_pos s k
  have hw : ∀ p : criticalProfiles k, 0 ≤ orderProfileWeight s p.1 :=
    fun p => orderProfileWeight_nonneg s p.1
  have hWsum : ∑ p : criticalProfiles k, orderProfileWeight s p.1 = W := by
    simp only [W, orderProfileCoefficient]
    exact Finset.sum_coe_sort (criticalProfiles k) (orderProfileWeight s)
  have h := finite_weighted_relative_error (fun p : criticalProfiles k => orderProfileWeight s p.1)
    (fun p => M p.1 / (2 : ℝ) ^ (s * p.1.kernelRank))
    (fun p => noncanonicalOrderConstant s *
      (2 : ℝ) ^ (-((p.1.c2 : ℝ) / 2 + p.1.v4 + p.1.e8))) G δ hw (by rw [hWsum]; exact hW) hG
    (fun p => herror p.1 p.2)
  rw [hWsum] at h
  have hnum : ∑ p : criticalProfiles k, orderProfileWeight s p.1 *
      (M p.1 / (2 : ℝ) ^ (s * p.1.kernelRank)) =
      ∑ p : criticalProfiles k, (p.1.weight : ℝ) * M p.1 := by
    apply Finset.sum_congr rfl
    intro p _
    unfold orderProfileWeight
    have : (2 : ℝ) ^ (s * p.1.kernelRank) ≠ 0 := by positivity
    field_simp
  rw [hnum] at h
  have hpart : (∑ p : criticalProfiles k, orderProfileWeight s p.1 *
      (noncanonicalOrderConstant s * (2 : ℝ) ^ (-((p.1.c2 : ℝ) / 2 + p.1.v4 + p.1.e8)))) / W ≤
      noncanonicalOrderConstant s * Ap * (2 : ℝ) ^ (-(3 * (k : ℝ)) / 16) := by
    have hsum : ∑ p : criticalProfiles k, orderProfileWeight s p.1 *
        (noncanonicalOrderConstant s * (2 : ℝ) ^ (-((p.1.c2 : ℝ) / 2 + p.1.v4 + p.1.e8))) =
        noncanonicalOrderConstant s * perturbedOrderCoefficient s k := by
      unfold perturbedOrderCoefficient
      rw [Finset.mul_sum, ← Finset.sum_coe_sort (criticalProfiles k)]
      apply Finset.sum_congr rfl
      intro p _
      ring
    rw [hsum, div_le_iff₀ hW]
    calc
      noncanonicalOrderConstant s * perturbedOrderCoefficient s k ≤
          noncanonicalOrderConstant s * (Ap * (2 : ℝ) ^ (-(3 * (k : ℝ)) / 16) * W) :=
        mul_le_mul_of_nonneg_left (hpert k) hν.le
      _ = _ := by ring
  calc
    _ ≤ _ := h
    _ ≤ _ := add_le_add le_rfl hpart

/-- The canonical error `κ R² 2^{-R/2}` is at most `512 κ 2^{-3R/16}`. -/
theorem canonicalOrderError_le (s R : ℕ) :
    canonicalOrderConstant s * (R : ℝ) ^ 2 * (2 : ℝ) ^ (-(R : ℝ) / 2) ≤
      canonicalOrderConstant s * 512 * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) := by
  have h512 := sq_mul_two_rpow_le (R : ℝ) (Nat.cast_nonneg R)
  have hκ := canonicalOrderConstant_pos s
  calc
    _ = canonicalOrderConstant s * ((R : ℝ) ^ 2 * (2 : ℝ) ^ (-(R : ℝ) / 2)) := by ring
    _ ≤ canonicalOrderConstant s * (512 * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16)) :=
      mul_le_mul_of_nonneg_left h512 hκ.le
    _ = _ := by ring

/-- The critical order moment at an even degree `2R` is the weighted benchmark up to a factor
`1 + O(2^{-3R/16})`. -/
theorem evenCriticalOrderMoment_relative_error (s : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ R : ℕ, 1 ≤ R →
      |criticalOrderMomentRatio s (2 * R) - 1| ≤ A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) := by
  obtain ⟨Ap, hAp, hpert⟩ := perturbedOrderCoefficient_le s
  have hκ := canonicalOrderConstant_pos s
  have hν := noncanonicalOrderConstant_pos s
  refine ⟨canonicalOrderConstant s * 512 + noncanonicalOrderConstant s * Ap, by positivity, ?_⟩
  intro R hR
  have hG : (0 : ℝ) < weightedGaussianSum s R := by exact_mod_cast weightedGaussianSum_pos s R
  have h := profileSector_relative_error s R
    (fun p => ∑ᶠ K : CriticalModelSubgroups p, (Nat.card K.1 : ℝ) ^ s) hG hpert
    (fun p hp => by
      have hrank : p.rank = R := (mem_criticalProfiles R p).mp hp
      have h := criticalModelOrderSum_relative_error s p (by rw [hrank]; exact hR)
      rw [hrank, ← div_div] at h
      exact h)
  have hratio : criticalOrderMomentRatio s (2 * R) =
      (∑ p : criticalProfiles R, (p.1.weight : ℝ) *
        ∑ᶠ K : CriticalModelSubgroups p.1, (Nat.card K.1 : ℝ) ^ s) /
        ((weightedGaussianSum s R : ℝ) * orderProfileCoefficient s R) := by
    unfold criticalOrderMomentRatio
    rw [criticalOrderMoment_even, evenCritical_orderSum, weightedBenchmark_even]
    have hf : ((2 * R).factorial : ℝ) ≠ 0 := by positivity
    rw [mul_assoc, mul_div_mul_left _ _ hf]
  rw [hratio]
  calc
    _ ≤ _ := h
    _ ≤ canonicalOrderConstant s * 512 * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) +
        noncanonicalOrderConstant s * Ap * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) :=
      add_le_add (canonicalOrderError_le s R) le_rfl
    _ = _ := by ring

end SymmetricSubgroupAsymptotics.OrderMoments

end
