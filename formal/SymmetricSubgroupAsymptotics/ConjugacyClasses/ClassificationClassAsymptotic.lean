import SymmetricSubgroupAsymptotics.OrderMoments.ClassificationInputs
import SymmetricSubgroupAsymptotics.ConjugacyClasses.OutsideClassPartition
import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassCountLogarithm

/-!
# The number of conjugacy classes of subgroups from the classification

The class sector estimates outside the binary frontier take the inputs of the order sector
estimates (`OrderMoments.PreE7Inputs`). With the critical estimate and the binary frontier at
`s = 0`, they give the number `s̃_n` of conjugacy classes of subgroups of `S_n`
(`subgroupClassCount_asymptotic_of_inputs`). From the classification of finite simple groups,
with `n = 2m` or `n = 2m + 1`,

* `s̃_{2m} = (1 + O(2^{-cm})) g_m c̃_m`,
* `s̃_{2m+1} = (1 + O(2^{-cm})) g_m (c̃_m + c̃_{m-1})`,

where `g_m = binaryGaussianSum m` and `c̃_m = classCoefficient m` is the coefficient of `x^m` in
`exp(x + 7x²/6 + x⁴/12)` (`classCoefficient_eq_quarticCoefficient`)
(`AxiomCFSGConditional.subgroupConjClassCount_asymptotic_of_cfsg`). In particular,
`log₂ s̃_n = n²/16 - (1/8) n log₂ n + O(n)`
(`AxiomCFSGConditional.logb_subgroupConjClassCount_of_cfsg`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics

open OrderMoments

/-- The class moments from the bundled inputs, the critical estimate, and the binary frontier. -/
theorem classMoment_asymptotic_of_inputs (s : ℕ) (I : PreE7Inputs)
    (hcritical : ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      |criticalClassMomentRatio s n - 1| ≤ A * (2 : ℝ) ^ (-a * (n : ℝ)))
    (B : ClassForwardEstimate s (ClassFrontierClosure.binaryFrontierClassRatio s)) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      |classMoment s n / classBenchmark s n - 1| ≤ A * (2 : ℝ) ^ (-c * (n : ℝ)) :=
  OutsideClassPartition.classMoment_asymptotic_of_sector_estimates I.hTracey I.hExceptional
    I.hcoarse s hcritical B
    (c3ClassEstimate I.hChief I.hWeight I.hindex I.published8 I.h18 I.hKP I.hOuter I.hcoarse s)
    (packetClassEstimate I.hChief I.hWeight I.hindex I.published8 I.h18 s)
    (largeClassRatio_classForwardEstimate s I.lit I.hgen I.hM4 I.hOuter I.D I.hLMM I.hcoarse
      I.hFS)

/-- The number of conjugacy classes of subgroups from the bundled inputs:
`s̃_n = B̃_0(n) (1 + O(2^{-cn}))`. -/
theorem subgroupClassCount_asymptotic_of_inputs (I : PreE7Inputs) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      |(subgroupClassCount n : ℝ) / classBenchmark 0 n - 1| ≤ A * (2 : ℝ) ^ (-c * (n : ℝ)) :=
  OutsideClassPartition.subgroupClassCount_asymptotic_of_sector_estimates I.hTracey
    I.hExceptional I.hcoarse
    (c3ClassEstimate I.hChief I.hWeight I.hindex I.published8 I.h18 I.hKP I.hOuter I.hcoarse 0)
    (packetClassEstimate I.hChief I.hWeight I.hindex I.published8 I.h18 0)
    (largeClassRatio_classForwardEstimate 0 I.lit I.hgen I.hM4 I.hOuter I.D I.hLMM I.hcoarse
      I.hFS)

/-- The degree form of the class count asymptotic, written in each parity. -/
theorem subgroupClassCount_parity_of_degree {c A : ℝ} (hc : 0 < c) (hA : 0 < A) {N₀ : ℕ}
    (h : ∀ n, N₀ ≤ n →
      |(subgroupClassCount n : ℝ) / classBenchmark 0 n - 1| ≤ A * (2 : ℝ) ^ (-c * (n : ℝ)))
    (m : ℕ) (hm : N₀ + 1 ≤ m) :
    |(subgroupClassCount (2 * m) : ℝ) / ((binaryGaussianSum m : ℝ) * classCoefficient m) - 1| ≤
        A * (2 : ℝ) ^ (-c * (m : ℝ)) ∧
      |(subgroupClassCount (2 * m + 1) : ℝ) /
          ((binaryGaussianSum m : ℝ) * (classCoefficient m + classCoefficient (m - 1))) - 1| ≤
        A * (2 : ℝ) ^ (-c * (m : ℝ)) := by
  have hm0 : 0 < m := by omega
  have hpow : ∀ k : ℕ, m ≤ k →
      A * (2 : ℝ) ^ (-c * (k : ℝ)) ≤ A * (2 : ℝ) ^ (-c * (m : ℝ)) := by
    intro k hk
    apply mul_le_mul_of_nonneg_left _ hA.le
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hk' : (m : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  constructor
  · have he := h (2 * m) (by omega)
    rw [classBenchmark_zero_even m] at he
    exact he.trans (hpow (2 * m) (by omega))
  · have ho := h (2 * m + 1) (by omega)
    rw [classBenchmark_zero_odd m hm0] at ho
    exact ho.trans (hpow (2 * m + 1) (by omega))

end SymmetricSubgroupAsymptotics

namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional

/-- The number `s̃_n` of conjugacy classes of subgroups of `S_n`, from the classification of
finite simple groups: `s̃_{2m} = (1 + O(2^{-cm})) g_m c̃_m` and
`s̃_{2m+1} = (1 + O(2^{-cm})) g_m (c̃_m + c̃_{m-1})`. -/
theorem subgroupConjClassCount_asymptotic_of_cfsg
    (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ m, N₀ ≤ m →
      |(subgroupConjClassCount (2 * m) : ℝ) /
            ((binaryGaussianSum m : ℝ) * classCoefficient m) - 1| ≤
          A * (2 : ℝ) ^ (-c * (m : ℝ)) ∧
        |(subgroupConjClassCount (2 * m + 1) : ℝ) /
            ((binaryGaussianSum m : ℝ) * (classCoefficient m + classCoefficient (m - 1))) - 1| ≤
          A * (2 : ℝ) ^ (-c * (m : ℝ)) := by
  obtain ⟨I⟩ := nonempty_preE7Inputs_of_cfsg hCFSG
  obtain ⟨c, A, hc, hA, N₀, h⟩ := subgroupClassCount_asymptotic_of_inputs I
  exact ⟨c, A, hc, hA, N₀ + 1, subgroupClassCount_parity_of_degree hc hA h⟩

/-- The number of conjugacy classes of subgroups of `S_n` is
`2^{n²/16 - (1/8) n log₂ n + O(n)}`, from the classification of finite simple groups. -/
theorem logb_subgroupConjClassCount_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |Real.logb 2 (subgroupConjClassCount n) -
          ((n : ℝ) ^ 2 / 16 - 1 / 8 * (n : ℝ) * Real.logb 2 n)| ≤ C * n := by
  obtain ⟨C₁, hC₁, N₁, h₁⟩ := logb_subgroupConjClassCount_ge_of_cfsg hCFSG
  obtain ⟨C₂, hC₂, N₂, h₂⟩ :=
    logb_subgroupConjClassCount_le_of_asymptotic (subgroupConjClassCount_asymptotic_of_cfsg hCFSG)
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, max N₁ N₂, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ha := h₁ n (le_of_max_le_left hn)
  have hb := h₂ n (le_of_max_le_right hn)
  have hm1 : C₁ * n ≤ max C₁ C₂ * n := mul_le_mul_of_nonneg_right (le_max_left _ _) hn0
  have hm2 : C₂ * n ≤ max C₁ C₂ * n := mul_le_mul_of_nonneg_right (le_max_right _ _) hn0
  rw [abs_le]
  constructor <;> linarith

end SymmetricSubgroupAsymptotics.AxiomCFSGConditional

end
