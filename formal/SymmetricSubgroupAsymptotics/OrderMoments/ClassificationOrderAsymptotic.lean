import SymmetricSubgroupAsymptotics.OrderMoments.ClassificationInputs
import SymmetricSubgroupAsymptotics.OrderMoments.OrderVarianceRatio

/-!
# The weighted asymptotic from the classification

For every `s`, `∑_{H ≤ S_n} |H|^s = (1 + O(2^{-cn})) · B_s(n)`, from the classification of finite
simple groups (`AxiomCFSGConditional.orderMoment_asymptotic_of_cfsg`). With `OrderMomentCorollary`,
it gives the mean and variance of the order of a random subgroup of `S_n`
(`AxiomCFSGConditional.orderMean_of_cfsg`, `AxiomCFSGConditional.orderVariance_of_cfsg`), and
`ln(Var(|G|)/E[|G|]²) = (21/2 - 7√2)√(n/12) + O(n^{1/4})`
(`AxiomCFSGConditional.orderVarianceLogRatio_of_cfsg`).

The inputs of `orderMoment_asymptotic_of_preE7Inputs` come from the classification by
`AxiomCFSGConditional.nonempty_preE7Inputs_of_cfsg` (`ClassificationInputs`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional

/-- For every `s`, `∑_{H ≤ S_n} |H|^s = (1 + O(2^{-cn})) · B_s(n)`, from the classification of
finite simple groups. -/
theorem orderMoment_asymptotic_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) (s : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      |OrderMoments.orderMoment s n / OrderMoments.weightedBenchmark s n - 1| ≤
        A * (2 : ℝ) ^ (-c * (n : ℝ)) := by
  obtain ⟨I⟩ := nonempty_preE7Inputs_of_cfsg hCFSG
  exact OrderMoments.orderMoment_asymptotic_of_inputs s I

/-- The mean of `|H|` over the subgroups `H` of `S_n`, from the classification of finite simple
groups. With `m = ⌊n/2⌋` and `θ_z = ∑_{u ∈ ℤ} 2^{-(u+z)²}`, it is `(1 + O(n^{-1/4}))` times
`(θ_{1/2}/θ_0)^{(-1)^m} 2^{(3m+1)/4} exp((7/√2 - 4)√(m/6) + ((2^{-1/4} - 1)/2)(96m)^{1/4} - 17/24)`,
and times `3·2^{-1/4}` if `n` is odd. -/
theorem orderMean_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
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
  OrderMoments.orderMean_of_weightedT1 (orderMoment_asymptotic_of_cfsg hCFSG)

/-- The variance of `|H|` over the subgroups `H` of `S_n`, from the classification of finite
simple groups. With `m = ⌊n/2⌋`, it is `(1 + O(n^{-1/4}))` times
`2^{(3m+2)/2} exp((5/2)√(m/6) + ((2^{-1/2} - 1)/2)(96m)^{1/4} - 35/16)`, and times `9·2^{-1/2}` if
`n` is odd. -/
theorem orderVariance_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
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
  OrderMoments.orderVariance_of_weightedT1 (orderMoment_asymptotic_of_cfsg hCFSG)

/-- For a uniform random subgroup `G` of `S_n`,
`ln(Var(|G|)/E[|G|]²) = (21/2 - 7√2)√(n/12) + O(n^{1/4})`, from the classification of finite
simple groups. So the standard deviation of `|G|` is `exp(Θ(√n))` times its mean. -/
theorem orderVarianceLogRatio_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |Real.log ((∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), ((Nat.card H : ℝ) -
            (∑ᶠ K : Subgroup (Equiv.Perm (Fin n)), (Nat.card K : ℝ)) / subgroupCount n) ^ 2) /
            subgroupCount n /
          ((∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), (Nat.card H : ℝ)) / subgroupCount n) ^ 2) -
        (21 / 2 - 7 * Real.sqrt 2) * Real.sqrt ((n : ℝ) / 12)| ≤
        C * (n : ℝ) ^ (1 / 4 : ℝ) :=
  OrderMoments.orderVarianceLogRatio_of_weightedT1 (orderMoment_asymptotic_of_cfsg hCFSG)

end SymmetricSubgroupAsymptotics.AxiomCFSGConditional

end
