import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassificationClassAsymptotic
import SymmetricSubgroupAsymptotics.ConjugacyClasses.OddWeightedClassMoment
import SymmetricSubgroupAsymptotics.ConjugacyClasses.WeightedBinaryClassRecurrence
import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassVarianceRatio

/-!
# The weighted class asymptotic from the classification

For every `s`, `∑_{H ≤ S_n} |N(H)| |H|^s / n! = (1 + O(2^{-cn})) B̃_s(n)`, from the classification
of finite simple groups (`AxiomCFSGConditional.classMoment_asymptotic_of_cfsg`). It combines the
sector estimates of `classMoment_asymptotic_of_inputs` with the weighted critical estimate
(`criticalClassMoment_relative_error_weighted`) and the binary frontier for every weight
(`WeightedBinaryClassRecurrence.binaryFrontierClassEstimate`). With `ClassMomentCorollary`, it gives
the mean and variance of the order of a subgroup of `S_n` whose conjugacy class is uniform
(`AxiomCFSGConditional.classOrderMean_of_cfsg`, `AxiomCFSGConditional.classOrderVariance_of_cfsg`),
and `ln(Var(|G|)/E[|G|]²) = (39√2/4 - 13)√(n/12) + O(n^{1/4})`
(`AxiomCFSGConditional.classOrderVarianceLogRatio_of_cfsg`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics

open OrderMoments

/-- The weighted class T1 from the bundled inputs. -/
theorem classWeightedT1_of_inputs (I : PreE7Inputs) : ClassWeightedT1 := fun s ↦
  classMoment_asymptotic_of_inputs s I (criticalClassMoment_relative_error_weighted s)
    (WeightedBinaryClassRecurrence.binaryFrontierClassEstimate s I.hcoarse)

end SymmetricSubgroupAsymptotics

namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional

/-- For every `s`, `∑_{H ≤ S_n} |N(H)| |H|^s / n! = (1 + O(2^{-cn})) B̃_s(n)`, from the
classification of finite simple groups. -/
theorem classMoment_asymptotic_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ClassWeightedT1 := by
  obtain ⟨I⟩ := nonempty_preE7Inputs_of_cfsg hCFSG
  exact classWeightedT1_of_inputs I

/-- The mean of `|G|` for a subgroup `G` of `S_n` whose conjugacy class is uniform, from the
classification of finite simple groups. With `m = ⌊n/2⌋` and `θ_z = ∑_{u ∈ ℤ} 2^{-(u+z)²}`, it is
`(1 + O(n^{-1/4}))` times `(θ_{1/2}/θ_0)^{(-1)^m} 2^{(3m+1)/4}
exp((13/(6√2) - 7/6)√(3m) + (2^{-1/4} - 1)(3m)^{1/4} - 71/48)`, and times `3·2^{-1/4}` if `n` is
odd. -/
theorem classOrderMean_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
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
  classOrderMean_of_classWeightedT1 (classMoment_asymptotic_of_cfsg hCFSG)

/-- The variance of `|G|` for a subgroup `G` of `S_n` whose conjugacy class is uniform, from the
classification of finite simple groups. With `m = ⌊n/2⌋`, it is `(1 + O(n^{-1/4}))` times
`2^{(3m+2)/2} exp((11/12)√(3m) + (2^{-1/2} - 1)(3m)^{1/4} - 143/32)`, and times `9·2^{-1/2}` if `n`
is odd. -/
theorem classOrderVariance_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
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
  classOrderVariance_of_classWeightedT1 (classMoment_asymptotic_of_cfsg hCFSG)

/-- For a subgroup `G` of `S_n` whose conjugacy class is uniform,
`ln(Var(|G|)/E[|G|]²) = (39√2/4 - 13)√(n/12) + O(n^{1/4})`, from the classification of finite
simple groups. -/
theorem classOrderVarianceLogRatio_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |Real.log ((∑ᶠ q : SubgroupConjClasses (Fin n), ((Nat.card q.out : ℝ) -
            (∑ᶠ q' : SubgroupConjClasses (Fin n), (Nat.card q'.out : ℝ)) /
              subgroupConjClassCount n) ^ 2) / subgroupConjClassCount n /
          ((∑ᶠ q : SubgroupConjClasses (Fin n), (Nat.card q.out : ℝ)) /
            subgroupConjClassCount n) ^ 2) -
        (39 * Real.sqrt 2 / 4 - 13) * Real.sqrt ((n : ℝ) / 12)| ≤
        C * (n : ℝ) ^ (1 / 4 : ℝ) :=
  classOrderVarianceLogRatio_of_classWeightedT1 (classMoment_asymptotic_of_cfsg hCFSG)

end SymmetricSubgroupAsymptotics.AxiomCFSGConditional

end
