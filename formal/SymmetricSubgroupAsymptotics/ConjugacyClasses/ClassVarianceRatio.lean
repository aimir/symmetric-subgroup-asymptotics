module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassMomentCorollary
public import SymmetricSubgroupAsymptotics.OrderMoments.OrderVarianceRatio

@[expose] public section

/-!
# The variance of the order relative to the square of its mean, over the classes

For a subgroup `G` of `S_n` in a uniform random conjugacy class of subgroups,
`ln(Var(|G|)/E[|G|]²) = (39√2/4 - 13)√(n/12) + O(n^{1/4})`
(`classOrderVarianceLogRatio_of_classWeightedT1`). With `n = 2m + ε`, the main terms of the mean
and the variance are `exp(classMeanLogMain ε m)` and `exp(classVarianceLogMain ε m)`, and
`classVarianceLogMain ε m - 2 classMeanLogMain ε m = (39√2/4 - 13)√(m/6) + O(m^{1/4})`
(`classVarianceLogMain_sub_two_classMeanLogMain`, `abs_classVarianceLogMain_sub_le`). The rest
is as for a uniform random subgroup (`OrderMoments.log_div_sq_of_estimates`).
-/

set_option autoImplicit false
noncomputable section

namespace SymmetricSubgroupAsymptotics

open OrderMoments

/-- `ln V - 2 ln M` for the main terms of the variance and the mean of `|G|` over the classes. -/
theorem classVarianceLogMain_sub_two_classMeanLogMain (ε m : ℕ) :
    classVarianceLogMain ε m - 2 * classMeanLogMain ε m =
      (39 * Real.sqrt 2 / 4 - 13) * Real.sqrt ((m : ℝ) / 6) +
        (((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1) - 2 * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) - 1)) *
          (3 * (m : ℝ)) ^ (1 / 4 : ℝ) +
        (Real.log 2 / 2 - 143 / 32 + 71 / 24 -
          2 * (-1 : ℝ) ^ m * Real.log (binaryTheta (1 / 2) / binaryTheta 0) +
          (ε : ℝ) * (Real.log (9 * (2 : ℝ) ^ (-(1 / 2 : ℝ))) -
            2 * Real.log (3 * (2 : ℝ) ^ (-(1 / 4 : ℝ))))) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  have h13 : 13 / (6 * Real.sqrt 2) = 13 / 12 * Real.sqrt 2 := by
    rw [div_eq_iff (by positivity)]
    nlinarith [h2]
  have hZ : Real.sqrt (3 * (m : ℝ)) = 3 * Real.sqrt 2 * Real.sqrt ((m : ℝ) / 6) := by
    rw [show (3 : ℝ) * m = (3 * Real.sqrt 2) ^ 2 * ((m : ℝ) / 6) by rw [mul_pow, h2]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  unfold classMeanLogMain classVarianceLogMain
  rw [h13, hZ]
  linear_combination (-13 / 2 * Real.sqrt ((m : ℝ) / 6)) * h2

/-- `ln V - 2 ln M = (39√2/4 - 13)√(n/12) + O(n^{1/4})` for the main terms of the variance and the
mean of `|G|` over the classes. -/
theorem abs_classVarianceLogMain_sub_le :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      |classVarianceLogMain (n % 2) (n / 2) - 2 * classMeanLogMain (n % 2) (n / 2) -
          (39 * Real.sqrt 2 / 4 - 13) * Real.sqrt ((n : ℝ) / 12)| ≤
        K * (n : ℝ) ^ (1 / 4 : ℝ) := by
  refine ⟨|39 * Real.sqrt 2 / 4 - 13| +
      3 * |((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1) - 2 * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) - 1)| +
      (|Real.log 2 / 2 - 143 / 32 + 71 / 24| +
        2 * |Real.log (binaryTheta (1 / 2) / binaryTheta 0)| +
        |Real.log (9 * (2 : ℝ) ^ (-(1 / 2 : ℝ))) - 2 * Real.log (3 * (2 : ℝ) ^ (-(1 / 4 : ℝ)))|) +
      1, by positivity, fun n hn ↦ ?_⟩
  rw [classVarianceLogMain_sub_two_classMeanLogMain]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hn' (by norm_num)
  obtain ⟨hXS, hSX⟩ := sqrt_div_six_le n
  have hY0 : 0 ≤ (3 * ((n / 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := by positivity
  have hYt := rpow_quarter_mul_half_le (a := 3) (by norm_num) (by norm_num) n
  have hs : |(-1 : ℝ) ^ (n / 2)| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  have hε0 : (0 : ℝ) ≤ ((n % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hε1 : ((n % 2 : ℕ) : ℝ) ≤ 1 := by
    have : n % 2 ≤ 1 := by omega
    exact_mod_cast this
  refine (abs_main_sub_le hXS hSX hY0 hYt ht hs hε0 hε1).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- `ln(Var(|G|)/E[|G|]²) = (39√2/4 - 13)√(n/12) + O(n^{1/4})` for a subgroup `G` of `S_n` in a
uniform random conjugacy class of subgroups, from the weighted class T1. -/
theorem classOrderVarianceLogRatio_of_classWeightedT1 (hT : ClassWeightedT1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |Real.log ((∑ᶠ q : SubgroupConjClasses (Fin n), ((Nat.card q.out : ℝ) -
            (∑ᶠ q' : SubgroupConjClasses (Fin n), (Nat.card q'.out : ℝ)) /
              subgroupClassCount n) ^ 2) / subgroupClassCount n /
          ((∑ᶠ q : SubgroupConjClasses (Fin n), (Nat.card q.out : ℝ)) /
            subgroupClassCount n) ^ 2) -
        (39 * Real.sqrt 2 / 4 - 13) * Real.sqrt ((n : ℝ) / 12)| ≤
        C * (n : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C₁, -, N₁, h₁⟩ := classOrderMean_of_classWeightedT1 hT
  obtain ⟨C₂, -, N₂, h₂⟩ := classOrderVariance_of_classWeightedT1 hT
  simp only [classMeanMain_eq] at h₁
  simp only [classVarianceMain_eq] at h₂
  exact log_div_sq_of_estimates abs_classVarianceLogMain_sub_le h₁ h₂

end SymmetricSubgroupAsymptotics
