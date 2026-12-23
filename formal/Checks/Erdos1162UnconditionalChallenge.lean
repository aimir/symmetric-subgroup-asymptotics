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

/-- All but an `O(2^{-cn})` fraction of the subgroups of `S_n` have all orbits of length at most
8. -/
theorem card_orbit_gt_eight_le :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) //
          ∃ x : Fin n, 8 < (MulAction.orbit H x).ncard} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupCount n :=
  AxiomCFSGConditional.card_orbit_gt_eight_le_of_cfsg CFSGComparator.classification

/-- All but an `O(2^{-cn})` fraction of the subgroups of `S_n` have an orbit of length 8. -/
theorem card_no_orbit_eight_le :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) //
          ¬ ∃ x : Fin n, (MulAction.orbit H x).ncard = 8} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupCount n :=
  AxiomCFSGConditional.card_no_orbit_eight_le_of_cfsg CFSGComparator.classification

/-- For even `n`, all but an `O(2^{-cn})` fraction of the subgroups of `S_n` are 2-groups. -/
theorem card_not_isPGroup_two_le :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ IsPGroup 2 H} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupCount n :=
  AxiomCFSGConditional.card_not_isPGroup_two_le_of_cfsg CFSGComparator.classification

/-- All but an `O(2^{-cn})` fraction of the subgroups of `S_n` are 2-groups or have a nilpotent
normal subgroup of index 2. -/
theorem card_not_isPGroup_two_or_nilpotent_le :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ (IsPGroup 2 H ∨
          ∃ M : Subgroup H, M.Normal ∧ M.index = 2 ∧ Group.IsNilpotent M)} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupCount n :=
  AxiomCFSGConditional.card_not_isPGroup_two_or_nilpotent_le_of_cfsg CFSGComparator.classification

/-- All but an `O(2^{-cn})` fraction of the subgroups of `S_n` are 2-groups or semidirect products
`A ⋊ P` of a normal subgroup `A` of order 3 and a 2-group `P`, in which some element of `P` inverts
`A`. -/
theorem card_not_isPGroup_two_or_inversionSemidirect_le :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ (IsPGroup 2 H ∨
          ∃ A P : Subgroup H, A.Normal ∧ Nat.card A = 3 ∧ IsPGroup 2 P ∧ A.IsComplement' P ∧
            ∃ p ∈ P, ∀ a ∈ A, p * a * p⁻¹ = a⁻¹)} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupCount n :=
  AxiomCFSGConditional.card_not_isPGroup_two_or_inversionSemidirect_le_of_cfsg
    CFSGComparator.classification

/-- For odd `n`, a subgroup of `S_n` is nilpotent with probability
`6 (48n)^{-1/4} (1 + O(n^{-1/4}))`. -/
theorem nilpotent_probability_odd :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
      |(Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Group.IsNilpotent H} : ℝ) /
          subgroupCount n / (6 * (48 * (n : ℝ)) ^ (-(1 / 4 : ℝ))) - 1| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
  AxiomCFSGConditional.nilpotent_probability_odd_of_cfsg CFSGComparator.classification

/-- For even `n`, the mean of `log₂ |H|` over the subgroups `H` of `S_n` is
`3n/8 + √(n/12) - (48n)^{1/4}/8 - 2/3 + O(n^{-1/4})`. -/
theorem orderLogMean_even :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), Real.logb 2 (Nat.card H)) / subgroupCount n -
          (3 * (n : ℝ) / 8 + Real.sqrt ((n : ℝ) / 12) - (48 * (n : ℝ)) ^ (1 / 4 : ℝ) / 8 -
            2 / 3)| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
  AxiomCFSGConditional.orderLogMean_even_of_cfsg CFSGComparator.classification

/-- For odd `n`, the mean of `log₂ |H|` over the subgroups `H` of `S_n` is
`3n/8 + √(n/12) - (48n)^{1/4}/8 + log₂ 3 - 31/24 + O(n^{-1/4})`. -/
theorem orderLogMean_odd :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), Real.logb 2 (Nat.card H)) / subgroupCount n -
          (3 * (n : ℝ) / 8 + Real.sqrt ((n : ℝ) / 12) - (48 * (n : ℝ)) ^ (1 / 4 : ℝ) / 8 +
            Real.logb 2 3 - 31 / 24)| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
  AxiomCFSGConditional.orderLogMean_odd_of_cfsg CFSGComparator.classification

/-- The variance of `log₂ |H|` over the subgroups `H` of `S_n` is
`√(n/12) + O(n^{1/4})`. -/
theorem orderLogVariance :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), (Real.logb 2 (Nat.card H) -
            (∑ᶠ K : Subgroup (Equiv.Perm (Fin n)), Real.logb 2 (Nat.card K)) /
              subgroupCount n) ^ 2) / subgroupCount n - Real.sqrt ((n : ℝ) / 12)| ≤
        C * (n : ℝ) ^ (1 / 4 : ℝ) :=
  AxiomCFSGConditional.orderLogVariance_of_cfsg CFSGComparator.classification

/-- `(log₂ |H| - E[log₂ |H|]) / (n/12)^{1/4}`, for a uniform random subgroup `H` of `S_n`,
converges in distribution to a standard normal variable. -/
theorem orderLogLimitLaw :
    ∃ μ : ℕ → MeasureTheory.ProbabilityMeasure ℝ,
      (∀ n : ℕ, (μ n : MeasureTheory.Measure ℝ) = (subgroupCount n : ENNReal)⁻¹ •
        MeasureTheory.Measure.sum (fun H : Subgroup (Equiv.Perm (Fin n)) ↦
          MeasureTheory.Measure.dirac ((Real.logb 2 (Nat.card H) -
              (∑ᶠ K : Subgroup (Equiv.Perm (Fin n)), Real.logb 2 (Nat.card K)) /
                subgroupCount n) / ((n : ℝ) / 12) ^ (1 / 4 : ℝ)))) ∧
      Tendsto μ atTop (nhds ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩) :=
  AxiomCFSGConditional.orderLogLimitLaw_of_cfsg CFSGComparator.classification

/-- For even `n`, all but an `O(2^{-cn})` fraction of the subgroups `H` of `S_n` are 2-groups of
exponent 4 and nilpotency class 2 whose derived subgroup, Frattini subgroup and center are equal,
with `|H| = 2^{d_2(H)} |Z(H)|`. -/
theorem card_not_isCentralFrattiniTwoGroup_le :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ (IsPGroup 2 H ∧ Monoid.exponent H = 4 ∧
          (∃ _ : Group.IsNilpotent H, Group.nilpotencyClass H = 2) ∧
          commutator H = frattini H ∧ frattini H = Subgroup.center H ∧
          Nat.card H = 2 ^ binaryQuotientRank H * Nat.card (Subgroup.center H))} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupCount n :=
  AxiomCFSGConditional.card_not_isCentralFrattiniTwoGroup_le_of_cfsg CFSGComparator.classification

/-- For even `n`, the mean of `d_2(H)` over the subgroups `H` of `S_n` is `n/4 + O(2^{-cn})`. -/
theorem binaryQuotientRankMean_even :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), (binaryQuotientRank H : ℝ)) / subgroupCount n -
          (n : ℝ) / 4| ≤ K * (2 : ℝ) ^ (-c * (n : ℝ)) :=
  AxiomCFSGConditional.binaryQuotientRankMean_even_of_cfsg CFSGComparator.classification

/-- For even `n`, the mean of `log₂ |Z(H)|` over the subgroups `H` of `S_n` is
`n/8 + √(n/12) - (48n)^{1/4}/8 - 2/3 + O(n^{-1/4})`. -/
theorem centerLogMean_even :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), Real.logb 2 (Nat.card (Subgroup.center H))) /
            subgroupCount n -
          ((n : ℝ) / 8 + Real.sqrt ((n : ℝ) / 12) - (48 * (n : ℝ)) ^ (1 / 4 : ℝ) / 8 - 2 / 3)| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
  AxiomCFSGConditional.centerLogMean_even_of_cfsg CFSGComparator.classification

/-- The number of conjugacy classes of subgroups of `S_n` is at least
`2^{n²/16 - (1/8) n log₂ n - O(n)}`. -/
theorem logb_subgroupConjClassCount_ge :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n : ℝ) ^ 2 / 16 - 1 / 8 * (n : ℝ) * Real.logb 2 n - C * n ≤
        Real.logb 2 (subgroupConjClassCount n) :=
  AxiomCFSGConditional.logb_subgroupConjClassCount_ge_of_cfsg CFSGComparator.classification

/-- Erdős problem 1162, in the statement of formal-conjectures: the number of subgroups of the
symmetric group of degree `n` is asymptotic to `erdos_1162.answer`. -/
theorem erdos_1162 : (fun n : ℕ ↦ (Erdos1162.f n : ℝ)) ~[atTop] Erdos1162.erdos_1162.answer :=
  AxiomCFSGConditional.erdos_1162_of_cfsg_alone CFSGComparator.classification

end SymmetricSubgroupAsymptotics
