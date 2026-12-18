import SymmetricSubgroupAsymptotics.Erdos1162
import Comparator.Challenge

/-! The main theorems without hypotheses.

The theorems of `Erdos1162.lean` assume the classification of finite simple groups, stated as
`TauCeti.ClassificationStatement`. AxiomMath's `CFSGComparator.classification` proves that
statement, and this file applies them to it. `criticalSubgroupCount_relative_error`, the count of
critical subgroups, needs no hypothesis and is proved in `AlmostAllSubgroupsCritical.lean`. -/

open Filter Asymptotics

namespace SymmetricSubgroupAsymptotics

/-- T1, T2 and T3. The number `s_n` of subgroups of `S_n` is
`(1 + O(2^{-cn})) · exactBenchmark n`, `(1 + O(1/n)) · saddleBenchmark n`, and
`(1 + firstCorrection n + O(n^{-1/2})) · elementaryBenchmark n`. -/
theorem allTargets : AllTargets :=
  AxiomCFSGConditional.allTargets_of_cfsg CFSGComparator.classification

/-- All but an `O(2^{-cn})` fraction of the subgroups of `S_n` are critical. -/
theorem noncriticalSubgroupCount_le :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ IsCriticalSubgroup n H} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupCount n :=
  AxiomCFSGConditional.noncriticalSubgroupCount_le_of_cfsg CFSGComparator.classification

/-- `log₂ s_n = n²/16 + (7/8) n log₂ n + O(n)`. -/
theorem logb_subgroupCount :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |Real.logb 2 (subgroupCount n) -
          ((n : ℝ) ^ 2 / 16 + 7 / 8 * (n : ℝ) * Real.logb 2 n)| ≤ C * n :=
  AxiomCFSGConditional.logb_subgroupCount_of_cfsg CFSGComparator.classification

/-- Erdős problem 1162, in the statement of formal-conjectures: the number of subgroups of the
symmetric group of degree `n` is asymptotic to `erdos_1162.answer`. -/
theorem erdos_1162 : (fun n : ℕ ↦ (Erdos1162.f n : ℝ)) ~[atTop] Erdos1162.erdos_1162.answer :=
  AxiomCFSGConditional.erdos_1162_of_cfsg_alone CFSGComparator.classification

end SymmetricSubgroupAsymptotics
