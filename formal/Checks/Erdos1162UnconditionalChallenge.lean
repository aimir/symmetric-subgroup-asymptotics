import SymmetricSubgroupAsymptotics.Erdos1162
import SymmetricSubgroupAsymptotics.OrderMoments.ClassificationOrderAsymptotic
import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassificationClassMoments
import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassificationClassStatistics
import Comparator.Challenge

/-! The main theorems without hypotheses.

The theorems of `Erdos1162.lean`, and those of the `Classification` files of `OrderMoments` and
`ConjugacyClasses`, assume the classification of finite simple groups, stated as
`TauCeti.ClassificationStatement`. AxiomMath's `CFSGComparator.classification` proves that
statement, and this file applies them to it. `criticalSubgroupCount_relative_error`, the count of
critical subgroups, needs no hypothesis and is proved in `AlmostAllSubgroupsCritical.lean`.

In the theorems on conjugacy classes, `SubgroupConjClasses (Fin n)` is the set of conjugacy classes
of subgroups of `S_n`, `subgroupConjClassCount n` is their number, and `q.out` is a subgroup in the
class `q`. So a statement on the classes `q` with a property of `q.out`, or on a mean over `q` of a
function of `q.out`, is about a subgroup of `S_n` in a uniform random conjugacy class. -/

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

/-- The mean of `|H|` over the subgroups `H` of `S_n`. With `m = ⌊n/2⌋` and
`θ_z = ∑_{u ∈ ℤ} 2^{-(u+z)²}`, it is `(1 + O(n^{-1/4}))` times
`(θ_{1/2}/θ_0)^{(-1)^m} 2^{(3m+1)/4} exp((7/√2 - 4)√(m/6) + ((2^{-1/4} - 1)/2)(96m)^{1/4} - 17/24)`,
and times `3·2^{-1/4}` if `n` is odd. -/
theorem orderMean :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), (Nat.card H : ℝ)) / subgroupCount n /
          (((∑' u : ℤ, (2 : ℝ) ^ (-(((u : ℝ) + 1 / 2) ^ 2))) /
              (∑' u : ℤ, (2 : ℝ) ^ (-((u : ℝ) ^ 2)))) ^ ((-1 : ℝ) ^ (n / 2)) *
            (2 : ℝ) ^ ((3 * ((n / 2 : ℕ) : ℝ) + 1) / 4) *
            Real.exp ((7 / Real.sqrt 2 - 4) * Real.sqrt (((n / 2 : ℕ) : ℝ) / 6) +
              ((2 : ℝ) ^ (-(1 / 4 : ℝ)) - 1) / 2 * (96 * ((n / 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) -
                17 / 24) *
            (3 * (2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (n % 2)) - 1| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
  AxiomCFSGConditional.orderMean_of_cfsg CFSGComparator.classification

/-- The variance of `|H|` over the subgroups `H` of `S_n`. With `m = ⌊n/2⌋`, it is
`(1 + O(n^{-1/4}))` times `2^{(3m+2)/2} exp((5/2)√(m/6) + ((2^{-1/2} - 1)/2)(96m)^{1/4} - 35/16)`,
and times `9·2^{-1/2}` if `n` is odd. -/
theorem orderVariance :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), ((Nat.card H : ℝ) -
            (∑ᶠ K : Subgroup (Equiv.Perm (Fin n)), (Nat.card K : ℝ)) / subgroupCount n) ^ 2) /
            subgroupCount n /
          ((2 : ℝ) ^ ((3 * ((n / 2 : ℕ) : ℝ) + 2) / 2) *
            Real.exp (5 / 2 * Real.sqrt (((n / 2 : ℕ) : ℝ) / 6) +
              ((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1) / 2 * (96 * ((n / 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) -
                35 / 16) *
            (9 * (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (n % 2)) - 1| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
  AxiomCFSGConditional.orderVariance_of_cfsg CFSGComparator.classification

/-- For a uniform random subgroup `G` of `S_n`,
`ln(Var(|G|)/E[|G|]²) = (21/2 - 7√2)√(n/12) + O(n^{1/4})`. So the standard deviation of `|G|` is
`exp(Θ(√n))` times its mean. -/
theorem orderVarianceLogRatio :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |Real.log ((∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), ((Nat.card H : ℝ) -
            (∑ᶠ K : Subgroup (Equiv.Perm (Fin n)), (Nat.card K : ℝ)) / subgroupCount n) ^ 2) /
            subgroupCount n /
          ((∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), (Nat.card H : ℝ)) / subgroupCount n) ^ 2) -
        (21 / 2 - 7 * Real.sqrt 2) * Real.sqrt ((n : ℝ) / 12)| ≤
        C * (n : ℝ) ^ (1 / 4 : ℝ) :=
  AxiomCFSGConditional.orderVarianceLogRatio_of_cfsg CFSGComparator.classification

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

/-- The number of conjugacy classes of subgroups of `S_n` is
`2^{n²/16 - (1/8) n log₂ n + O(n)}`. -/
theorem logb_subgroupConjClassCount :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |Real.logb 2 (subgroupConjClassCount n) -
          ((n : ℝ) ^ 2 / 16 - 1 / 8 * (n : ℝ) * Real.logb 2 n)| ≤ C * n :=
  AxiomCFSGConditional.logb_subgroupConjClassCount_of_cfsg CFSGComparator.classification

/-- The number `s̃_n` of conjugacy classes of subgroups of `S_n`. With `n = 2m` or `n = 2m + 1`,
`s̃_{2m} = (1 + O(2^{-cm})) g_m c̃_m` and `s̃_{2m+1} = (1 + O(2^{-cm})) g_m (c̃_m + c̃_{m-1})`,
where `g_m = binaryGaussianSum m` and `c̃_m = classCoefficient m` is the coefficient of `x^m` in
`exp(x + 7x²/6 + x⁴/12)`. -/
theorem subgroupConjClassCount_asymptotic :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ m, N₀ ≤ m →
      |(subgroupConjClassCount (2 * m) : ℝ) /
            ((binaryGaussianSum m : ℝ) * classCoefficient m) - 1| ≤
          A * (2 : ℝ) ^ (-c * (m : ℝ)) ∧
        |(subgroupConjClassCount (2 * m + 1) : ℝ) /
            ((binaryGaussianSum m : ℝ) * (classCoefficient m + classCoefficient (m - 1))) - 1| ≤
          A * (2 : ℝ) ^ (-c * (m : ℝ)) :=
  AxiomCFSGConditional.subgroupConjClassCount_asymptotic_of_cfsg CFSGComparator.classification

/-- All but an `O(2^{-cn})` fraction of the conjugacy classes of subgroups of `S_n` consist of
critical subgroups. -/
theorem noncriticalClassCount_le :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {q : SubgroupConjClasses (Fin n) // ¬ IsCriticalSubgroup n q.out} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupConjClassCount n :=
  AxiomCFSGConditional.noncriticalClassCount_le_of_cfsg CFSGComparator.classification

/-- All but an `O(2^{-cn})` fraction of the conjugacy classes of subgroups of `S_n` consist of
subgroups with all orbits of length at most 8. -/
theorem classCount_orbit_gt_eight_le :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {q : SubgroupConjClasses (Fin n) //
          ∃ x : Fin n, 8 < (MulAction.orbit q.out x).ncard} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupConjClassCount n :=
  AxiomCFSGConditional.classCount_orbit_gt_eight_le_of_cfsg CFSGComparator.classification

/-- All but an `O(2^{-cn})` fraction of the conjugacy classes of subgroups of `S_n` consist of
subgroups with an orbit of length 8. -/
theorem classCount_no_orbit_eight_le :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {q : SubgroupConjClasses (Fin n) //
          ¬ ∃ x : Fin n, (MulAction.orbit q.out x).ncard = 8} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupConjClassCount n :=
  AxiomCFSGConditional.classCount_no_orbit_eight_le_of_cfsg CFSGComparator.classification

/-- For even `n`, all but an `O(2^{-cn})` fraction of the conjugacy classes of subgroups of `S_n`
consist of 2-groups. -/
theorem classCount_not_isPGroup_two_le :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      (Nat.card {q : SubgroupConjClasses (Fin n) // ¬ IsPGroup 2 q.out} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupConjClassCount n :=
  AxiomCFSGConditional.classCount_not_isPGroup_two_le_of_cfsg CFSGComparator.classification

/-- All but an `O(2^{-cn})` fraction of the conjugacy classes of subgroups of `S_n` consist of
2-groups or of groups with a nilpotent normal subgroup of index 2. -/
theorem classCount_not_isPGroup_two_or_nilpotent_le :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {q : SubgroupConjClasses (Fin n) // ¬ (IsPGroup 2 q.out ∨
          ∃ M : Subgroup q.out, M.Normal ∧ M.index = 2 ∧ Group.IsNilpotent M)} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupConjClassCount n :=
  AxiomCFSGConditional.classCount_not_isPGroup_two_or_nilpotent_le_of_cfsg
    CFSGComparator.classification

/-- All but an `O(2^{-cn})` fraction of the conjugacy classes of subgroups of `S_n` consist of
2-groups or of semidirect products `A ⋊ P` of a normal subgroup `A` of order 3 and a 2-group `P`,
in which some element of `P` inverts `A`. -/
theorem classCount_not_isPGroup_two_or_isInversionSemidirect_le :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {q : SubgroupConjClasses (Fin n) // ¬ (IsPGroup 2 q.out ∨
          ∃ A P : Subgroup q.out, A.Normal ∧ Nat.card A = 3 ∧ IsPGroup 2 P ∧ A.IsComplement' P ∧
            ∃ p ∈ P, ∀ a ∈ A, p * a * p⁻¹ = a⁻¹)} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupConjClassCount n :=
  AxiomCFSGConditional.classCount_not_isPGroup_two_or_isInversionSemidirect_le_of_cfsg
    CFSGComparator.classification

/-- For odd `n`, a subgroup of `S_n` in a uniform random conjugacy class is nilpotent with
probability `(3n/2)^{-1/4} (1 + O(n^{-1/4}))`. -/
theorem nilpotent_classProbability_odd :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
      |(Nat.card {q : SubgroupConjClasses (Fin n) // Group.IsNilpotent q.out} : ℝ) /
            subgroupConjClassCount n / (3 * (n : ℝ) / 2) ^ (-(1 / 4 : ℝ)) - 1| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
  AxiomCFSGConditional.nilpotent_classProbability_odd_of_cfsg CFSGComparator.classification

/-- For even `n`, the mean of `log₂ |G|`, for a subgroup `G` of `S_n` in a uniform random conjugacy
class, is `3n/8 + (5/4)√(n/6) - (3n/2)^{1/4}/4 - 35/24 + O(n^{-1/4})`. -/
theorem classOrderLogMean_even :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |(∑ᶠ q : SubgroupConjClasses (Fin n), Real.logb 2 (Nat.card q.out)) /
            subgroupConjClassCount n -
          (3 * (n : ℝ) / 8 + 5 / 4 * Real.sqrt ((n : ℝ) / 6) -
            (3 * (n : ℝ) / 2) ^ (1 / 4 : ℝ) / 4 - 35 / 24)| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
  AxiomCFSGConditional.classOrderLogMean_even_of_cfsg CFSGComparator.classification

/-- For odd `n`, the mean of `log₂ |G|`, for a subgroup `G` of `S_n` in a uniform random conjugacy
class, is `3n/8 + (5/4)√(n/6) - (3n/2)^{1/4}/4 + log₂ 3 - 25/12 + O(n^{-1/4})`. -/
theorem classOrderLogMean_odd :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
      |(∑ᶠ q : SubgroupConjClasses (Fin n), Real.logb 2 (Nat.card q.out)) /
            subgroupConjClassCount n -
          (3 * (n : ℝ) / 8 + 5 / 4 * Real.sqrt ((n : ℝ) / 6) -
            (3 * (n : ℝ) / 2) ^ (1 / 4 : ℝ) / 4 + Real.logb 2 3 - 25 / 12)| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
  AxiomCFSGConditional.classOrderLogMean_odd_of_cfsg CFSGComparator.classification

/-- The variance of `log₂ |G|`, for a subgroup `G` of `S_n` in a uniform random conjugacy class, is
`(7/8)√(n/6) + O(n^{1/4})`. -/
theorem classOrderLogVariance :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(∑ᶠ q : SubgroupConjClasses (Fin n), (Real.logb 2 (Nat.card q.out) -
            (∑ᶠ q' : SubgroupConjClasses (Fin n), Real.logb 2 (Nat.card q'.out)) /
              subgroupConjClassCount n) ^ 2) / subgroupConjClassCount n -
          7 / 8 * Real.sqrt ((n : ℝ) / 6)| ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) :=
  AxiomCFSGConditional.classOrderLogVariance_of_cfsg CFSGComparator.classification

/-- `(log₂ |G| - E[log₂ |G|]) / (49n/384)^{1/4}`, for a subgroup `G` of `S_n` in a uniform random
conjugacy class, converges in distribution to a standard normal variable. -/
theorem classOrderLogLimitLaw :
    ∃ μ : ℕ → MeasureTheory.ProbabilityMeasure ℝ,
      (∀ n : ℕ, (μ n : MeasureTheory.Measure ℝ) = (subgroupConjClassCount n : ENNReal)⁻¹ •
        MeasureTheory.Measure.sum (fun q : SubgroupConjClasses (Fin n) ↦
          MeasureTheory.Measure.dirac ((Real.logb 2 (Nat.card q.out) -
              (∑ᶠ q' : SubgroupConjClasses (Fin n), Real.logb 2 (Nat.card q'.out)) /
                subgroupConjClassCount n) / (49 * (n : ℝ) / 384) ^ (1 / 4 : ℝ)))) ∧
      Tendsto μ atTop (nhds ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩) :=
  AxiomCFSGConditional.classOrderLogLimitLaw_of_cfsg CFSGComparator.classification

/-- The mean of `|G|`, for a subgroup `G` of `S_n` in a uniform random conjugacy class. With
`m = ⌊n/2⌋` and `θ_z = ∑_{u ∈ ℤ} 2^{-(u+z)²}`, it is `(1 + O(n^{-1/4}))` times
`(θ_{1/2}/θ_0)^{(-1)^m} 2^{(3m+1)/4} exp((13/(6√2) - 7/6)√(3m) + (2^{-1/4} - 1)(3m)^{1/4} - 71/48)`,
and times `3·2^{-1/4}` if `n` is odd. -/
theorem classOrderMean :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(∑ᶠ q : SubgroupConjClasses (Fin n), (Nat.card q.out : ℝ)) / subgroupConjClassCount n /
          (((∑' u : ℤ, (2 : ℝ) ^ (-(((u : ℝ) + 1 / 2) ^ 2))) /
              (∑' u : ℤ, (2 : ℝ) ^ (-((u : ℝ) ^ 2)))) ^ ((-1 : ℝ) ^ (n / 2)) *
            (2 : ℝ) ^ ((3 * ((n / 2 : ℕ) : ℝ) + 1) / 4) *
            Real.exp ((13 / (6 * Real.sqrt 2) - 7 / 6) * Real.sqrt (3 * ((n / 2 : ℕ) : ℝ)) +
              ((2 : ℝ) ^ (-(1 / 4 : ℝ)) - 1) * (3 * ((n / 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) -
                71 / 48) *
            (3 * (2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (n % 2)) - 1| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
  AxiomCFSGConditional.classOrderMean_of_cfsg CFSGComparator.classification

/-- The variance of `|G|`, for a subgroup `G` of `S_n` in a uniform random conjugacy class. With
`m = ⌊n/2⌋`, it is `(1 + O(n^{-1/4}))` times
`2^{(3m+2)/2} exp((11/12)√(3m) + (2^{-1/2} - 1)(3m)^{1/4} - 143/32)`, and times `9·2^{-1/2}` if `n`
is odd. -/
theorem classOrderVariance :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(∑ᶠ q : SubgroupConjClasses (Fin n), ((Nat.card q.out : ℝ) -
            (∑ᶠ q' : SubgroupConjClasses (Fin n), (Nat.card q'.out : ℝ)) /
              subgroupConjClassCount n) ^ 2) / subgroupConjClassCount n /
          ((2 : ℝ) ^ ((3 * ((n / 2 : ℕ) : ℝ) + 2) / 2) *
            Real.exp (11 / 12 * Real.sqrt (3 * ((n / 2 : ℕ) : ℝ)) +
              ((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1) * (3 * ((n / 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) -
                143 / 32) *
            (9 * (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (n % 2)) - 1| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
  AxiomCFSGConditional.classOrderVariance_of_cfsg CFSGComparator.classification

/-- For a subgroup `G` of `S_n` in a uniform random conjugacy class,
`ln(Var(|G|)/E[|G|]²) = (39√2/4 - 13)√(n/12) + O(n^{1/4})`. -/
theorem classOrderVarianceLogRatio :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |Real.log ((∑ᶠ q : SubgroupConjClasses (Fin n), ((Nat.card q.out : ℝ) -
            (∑ᶠ q' : SubgroupConjClasses (Fin n), (Nat.card q'.out : ℝ)) /
              subgroupConjClassCount n) ^ 2) / subgroupConjClassCount n /
          ((∑ᶠ q : SubgroupConjClasses (Fin n), (Nat.card q.out : ℝ)) /
            subgroupConjClassCount n) ^ 2) -
        (39 * Real.sqrt 2 / 4 - 13) * Real.sqrt ((n : ℝ) / 12)| ≤
        C * (n : ℝ) ^ (1 / 4 : ℝ) :=
  AxiomCFSGConditional.classOrderVarianceLogRatio_of_cfsg CFSGComparator.classification

/-- For even `n`, all but an `O(2^{-cn})` fraction of the conjugacy classes of subgroups of `S_n`
consist of 2-groups of exponent 4 and nilpotency class 2 whose derived subgroup, Frattini subgroup
and center are equal, with `|H| = 2^{d_2(H)} |Z(H)|`. -/
theorem classCount_not_isCentralFrattiniTwoGroup_le :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      (Nat.card {q : SubgroupConjClasses (Fin n) // ¬ (IsPGroup 2 q.out ∧
          Monoid.exponent q.out = 4 ∧
          (∃ _ : Group.IsNilpotent q.out, Group.nilpotencyClass q.out = 2) ∧
          commutator q.out = frattini q.out ∧ frattini q.out = Subgroup.center q.out ∧
          Nat.card q.out = 2 ^ binaryQuotientRank q.out *
            Nat.card (Subgroup.center q.out))} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupConjClassCount n :=
  AxiomCFSGConditional.classCount_not_isCentralFrattiniTwoGroup_le_of_cfsg
    CFSGComparator.classification

/-- For even `n`, the mean of `d_2(G)`, for a subgroup `G` of `S_n` in a uniform random conjugacy
class, is `n/4 + O(2^{-cn})`. -/
theorem classBinaryQuotientRankMean_even :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |(∑ᶠ q : SubgroupConjClasses (Fin n), (binaryQuotientRank q.out : ℝ)) /
          subgroupConjClassCount n - (n : ℝ) / 4| ≤ K * (2 : ℝ) ^ (-c * (n : ℝ)) :=
  AxiomCFSGConditional.classBinaryQuotientRankMean_even_of_cfsg CFSGComparator.classification

/-- For even `n`, the mean of `log₂ |Z(G)|`, for a subgroup `G` of `S_n` in a uniform random
conjugacy class, is `n/8 + (5/4)√(n/6) - (3n/2)^{1/4}/4 - 35/24 + O(n^{-1/4})`. -/
theorem classCenterLogMean_even :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |(∑ᶠ q : SubgroupConjClasses (Fin n), Real.logb 2 (Nat.card (Subgroup.center q.out))) /
            subgroupConjClassCount n -
          ((n : ℝ) / 8 + 5 / 4 * Real.sqrt ((n : ℝ) / 6) -
            (3 * (n : ℝ) / 2) ^ (1 / 4 : ℝ) / 4 - 35 / 24)| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
  AxiomCFSGConditional.classCenterLogMean_even_of_cfsg CFSGComparator.classification

/-- Erdős problem 1162, in the statement of formal-conjectures: the number of subgroups of the
symmetric group of degree `n` is asymptotic to `erdos_1162.answer`. -/
theorem erdos_1162 : (fun n : ℕ ↦ (Erdos1162.f n : ℝ)) ~[atTop] Erdos1162.erdos_1162.answer :=
  AxiomCFSGConditional.erdos_1162_of_cfsg_alone CFSGComparator.classification

end SymmetricSubgroupAsymptotics
