module

public import SymmetricSubgroupAsymptotics.OrderMoments.RemainderOrderFrontier
public import SymmetricSubgroupAsymptotics.OrderMoments.CriticalOrderMoment

@[expose] public section

/-!
# Closure of the order-weighted frontier

The weighted form of `OrdinaryFrontierClosure`. The weighted remainder of degree `n` is at most
the outside-`Fits` frontier, the weighted marker row, and the binary frontier
(`remainderOrderMomentRatio_le_frontier`). Two forward estimates, one for each frontier, then
give `orderMoment s n = B_s(n)(1 + O(2^{-cn}))`
(`orderMoment_asymptotic_of_frontier_estimates`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators

namespace SymmetricSubgroupAsymptotics.OrderMoments.OrderFrontierClosure

open RemainderOrderFrontier

/-- The weighted marker kernel, indexed by the degree. -/
def markerKernel (s n m : ℕ) : ℝ := MarkerKernel.kernel s (halfDegree n) (parity n) m

theorem markerKernel_nonneg (s n m : ℕ) : 0 ≤ markerKernel s n m :=
  MarkerKernel.kernel_nonneg _ _ _ _

theorem eventually_markerRow_le (s : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (∑ m ∈ Finset.range n, markerKernel s n m) ≤
        (2 : ℝ) ^ (1 / 20 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 20) := by
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (MarkerKernel.eventually_both_parities s)
  filter_upwards [eventually_ge_atTop (2 * N0)] with n hn
  have hhalf : N0 ≤ halfDegree n := by unfold halfDegree; omega
  have hparity : parity n ≤ 1 := by unfold parity; omega
  have hrow := hN0 (halfDegree n) hhalf (parity n) hparity
  have hreal : (n : ℝ) ≤ 2 * (halfDegree n : ℝ) + 1 := by
    have hnat := MarkerDegreeForwardRow.degree_identity n
    exact_mod_cast (show n ≤ 2 * halfDegree n + 1 by omega)
  calc
    _ ≤ (2 : ℝ) ^ (-(halfDegree n : ℝ) / 10) := by
      simpa only [MarkerDegreeForwardRow.degree_identity, markerKernel] using hrow
    _ ≤ _ := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith

/-- The weighted form of `OrdinaryFrontierClosure.outsideFrontierRatio`. -/
def outsideFrontierOrderRatio (s n : ℕ) : ℝ :=
  outsideFitsOrderRatio s (halfDegree n) (parity n)

/-- The weighted form of `OrdinaryFrontierClosure.binaryFrontierRatio`. In odd degree the
binary error ratio carries the coefficient of the odd zero-defect family. -/
def binaryFrontierOrderRatio (s n : ℕ) : ℝ :=
  (if parity n = 0 then 1 else oddCoefficient s (halfDegree n)) *
    binaryErrorOrderRatio s (halfDegree n)

theorem remainderOrderMomentRatio_le_frontier (s n : ℕ) :
    remainderOrderMomentRatio s n ≤
      outsideFrontierOrderRatio s n +
        (∑ m ∈ Finset.range n, markerKernel s n m * orderMomentRatio s m) +
        binaryFrontierOrderRatio s n := by
  have hdeg := MarkerDegreeForwardRow.degree_identity n
  have hp : parity n ≤ 1 := by unfold parity; omega
  have h := remainderOrderMomentRatio_le s (halfDegree n) (parity n) hp
  rw [hdeg] at h
  exact h

/-- A forward estimate in the form used by `orderMoment_asymptotic_of_recurrence`. -/
structure OrderForwardEstimate (s : ℕ) (error : ℕ → ℝ) where
  scalar : ℕ → ℝ
  kernel : ℕ → ℕ → ℝ
  threshold : ℕ
  rate : ℝ
  scalarConst : ℝ
  rowConst : ℝ
  rate_pos : 0 < rate
  scalarConst_pos : 0 < scalarConst
  rowConst_nonneg : 0 ≤ rowConst
  kernel_nonneg :
    ∀ n, threshold ≤ n → ∀ m ∈ Finset.range n, 0 ≤ kernel n m
  recurrence :
    ∀ n, threshold ≤ n →
      error n ≤ scalar n + ∑ m ∈ Finset.range n, kernel n m * orderMomentRatio s m
  scalar_decay :
    ∀ n, threshold ≤ n → scalar n ≤ scalarConst * (2 : ℝ) ^ (-rate * (n : ℝ))
  row_decay :
    ∀ n, threshold ≤ n →
      (∑ m ∈ Finset.range n, kernel n m) ≤ rowConst * (2 : ℝ) ^ (-rate * (n : ℝ))

/-- The weighted form of `OrdinaryFrontierClosure.T1_of_frontier_estimates`: forward
estimates for the two frontiers give the order moments. -/
theorem orderMoment_asymptotic_of_frontier_estimates (s : ℕ)
    (O : OrderForwardEstimate s (outsideFrontierOrderRatio s))
    (B : OrderForwardEstimate s (binaryFrontierOrderRatio s)) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      |orderMoment s n / weightedBenchmark s n - 1| ≤ K * (2 : ℝ) ^ (-c * (n : ℝ)) := by
  obtain ⟨NM, hmarker⟩ := Filter.eventually_atTop.mp (eventually_markerRow_le s)
  obtain ⟨A, hA, hcritical⟩ := criticalOrderMoment_relative_error s
  let N0 : ℕ := max 2 (max O.threshold (max B.threshold NM))
  let c : ℝ := min (1 / 20) (min O.rate B.rate)
  let Cs : ℝ := O.scalarConst + B.scalarConst
  let Ck : ℝ := (2 : ℝ) ^ (1 / 20 : ℝ) + O.rowConst + B.rowConst
  have hc : 0 < c := lt_min (by norm_num) (lt_min O.rate_pos B.rate_pos)
  have hCs : 0 < Cs := add_pos O.scalarConst_pos B.scalarConst_pos
  have hCk : 0 ≤ Ck :=
    add_nonneg (add_nonneg (Real.rpow_nonneg (by norm_num) _) O.rowConst_nonneg)
      B.rowConst_nonneg
  have hcM : c ≤ (1 / 20 : ℝ) := min_le_left _ _
  have hcO : c ≤ O.rate :=
    (min_le_right (1 / 20 : ℝ) (min O.rate B.rate)).trans (min_le_left O.rate B.rate)
  have hcB : c ≤ B.rate :=
    (min_le_right (1 / 20 : ℝ) (min O.rate B.rate)).trans (min_le_right O.rate B.rate)
  have hpow : ∀ r : ℝ, c ≤ r → ∀ n : ℕ,
      (2 : ℝ) ^ (-r * (n : ℝ)) ≤ (2 : ℝ) ^ (-c * (n : ℝ)) := by
    intro r hr n
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  apply orderMoment_asymptotic_of_recurrence s
    (scalar := fun n => O.scalar n + B.scalar n)
    (kernel := fun n m => markerKernel s n m + O.kernel n m + B.kernel n m)
    (N := N0) (c := c) (Cs := Cs) (Ck := Ck) (a := 3 / 32) (A := A)
    hc hCs hCk (by norm_num) hA
  · intro n hn
    exact hcritical n (by dsimp [N0] at hn; omega)
  · intro n hn m hm
    have hnO : O.threshold ≤ n := by dsimp [N0] at hn; omega
    have hnB : B.threshold ≤ n := by dsimp [N0] at hn; omega
    exact add_nonneg (add_nonneg (markerKernel_nonneg s n m) (O.kernel_nonneg n hnO m hm))
      (B.kernel_nonneg n hnB m hm)
  · intro n hn
    have hnO : O.threshold ≤ n := by dsimp [N0] at hn; omega
    have hnB : B.threshold ≤ n := by dsimp [N0] at hn; omega
    have hf := remainderOrderMomentRatio_le_frontier s n
    have ho := O.recurrence n hnO
    have hb := B.recurrence n hnB
    have hsum :
        (∑ m ∈ Finset.range n,
          (markerKernel s n m + O.kernel n m + B.kernel n m) * orderMomentRatio s m) =
          (∑ m ∈ Finset.range n, markerKernel s n m * orderMomentRatio s m) +
          (∑ m ∈ Finset.range n, O.kernel n m * orderMomentRatio s m) +
          (∑ m ∈ Finset.range n, B.kernel n m * orderMomentRatio s m) := by
      simp only [add_mul, Finset.sum_add_distrib]
    rw [hsum]
    linarith
  · intro n hn
    have hnO : O.threshold ≤ n := by dsimp [N0] at hn; omega
    have hnB : B.threshold ≤ n := by dsimp [N0] at hn; omega
    calc
      O.scalar n + B.scalar n ≤
          O.scalarConst * (2 : ℝ) ^ (-O.rate * (n : ℝ)) +
          B.scalarConst * (2 : ℝ) ^ (-B.rate * (n : ℝ)) :=
        add_le_add (O.scalar_decay n hnO) (B.scalar_decay n hnB)
      _ ≤ O.scalarConst * (2 : ℝ) ^ (-c * (n : ℝ)) +
          B.scalarConst * (2 : ℝ) ^ (-c * (n : ℝ)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (hpow O.rate hcO n) O.scalarConst_pos.le)
          (mul_le_mul_of_nonneg_left (hpow B.rate hcB n) B.scalarConst_pos.le)
      _ = Cs * (2 : ℝ) ^ (-c * (n : ℝ)) := by dsimp [Cs]; ring
  · intro n hn
    have hnO : O.threshold ≤ n := by dsimp [N0] at hn; omega
    have hnB : B.threshold ≤ n := by dsimp [N0] at hn; omega
    have hnM : NM ≤ n := by dsimp [N0] at hn; omega
    have hpowM : (2 : ℝ) ^ (-(n : ℝ) / 20) ≤ (2 : ℝ) ^ (-c * (n : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hsum :
        (∑ m ∈ Finset.range n, (markerKernel s n m + O.kernel n m + B.kernel n m)) =
          (∑ m ∈ Finset.range n, markerKernel s n m) +
          (∑ m ∈ Finset.range n, O.kernel n m) +
          (∑ m ∈ Finset.range n, B.kernel n m) := by
      simp only [Finset.sum_add_distrib]
    rw [hsum]
    calc
      _ ≤ (2 : ℝ) ^ (1 / 20 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 20) +
            O.rowConst * (2 : ℝ) ^ (-O.rate * (n : ℝ)) +
            B.rowConst * (2 : ℝ) ^ (-B.rate * (n : ℝ)) :=
        add_le_add (add_le_add (hmarker n hnM) (O.row_decay n hnO)) (B.row_decay n hnB)
      _ ≤ (2 : ℝ) ^ (1 / 20 : ℝ) * (2 : ℝ) ^ (-c * (n : ℝ)) +
            O.rowConst * (2 : ℝ) ^ (-c * (n : ℝ)) +
            B.rowConst * (2 : ℝ) ^ (-c * (n : ℝ)) :=
        add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left hpowM (by positivity))
            (mul_le_mul_of_nonneg_left (hpow O.rate hcO n) O.rowConst_nonneg))
          (mul_le_mul_of_nonneg_left (hpow B.rate hcB n) B.rowConst_nonneg)
      _ = Ck * (2 : ℝ) ^ (-c * (n : ℝ)) := by dsimp [Ck]; ring

end SymmetricSubgroupAsymptotics.OrderMoments.OrderFrontierClosure

end
