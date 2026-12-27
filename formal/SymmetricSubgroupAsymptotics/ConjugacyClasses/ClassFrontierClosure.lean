module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.RemainderClassFrontier
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.BinaryClassRecurrence
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassForwardEstimates

@[expose] public section

/-!
# Closure of the class frontier

The class form of `OrderFrontierClosure`. The class remainder of degree `n` is at most the
outside-`Fits` frontier, the class marker row, and the binary frontier
(`remainderClassMomentRatio_le_frontier`). The critical estimate and two class forward estimates,
one for each frontier, give `classMoment s n = B̃_s(n)(1 + O(2^{-cn}))`
(`classMoment_asymptotic_of_frontier_estimates`).

At `s = 0` the critical estimate is proved, and the binary recurrence of `BinaryClassRecurrence`,
indexed by the half-degree, is a forward estimate for the binary frontier
(`binaryFrontierClassEstimate`). So a forward estimate for the outside frontier gives the number
of conjugacy classes of subgroups (`subgroupClassCount_asymptotic_of_outside_estimate`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators

namespace SymmetricSubgroupAsymptotics.ClassFrontierClosure

open RemainderClassFrontier

/-! ### The frontier -/

/-- The class marker kernel, indexed by the degree. -/
def markerKernel (s n m : ℕ) : ℝ := MarkerClassKernel.kernel s (halfDegree n) (parity n) m

theorem markerKernel_nonneg (s n m : ℕ) : 0 ≤ markerKernel s n m :=
  MarkerClassKernel.kernel_nonneg _ _ _ _

theorem eventually_markerRow_le (s : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (∑ m ∈ Finset.range n, markerKernel s n m) ≤
        (2 : ℝ) ^ (1 / 20 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 20) := by
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (MarkerClassKernel.eventually_both_parities s)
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

/-- The class frontier outside `Fits`, indexed by the degree. -/
def outsideFrontierClassRatio (s n : ℕ) : ℝ :=
  outsideClassRatio s (halfDegree n) (parity n)

/-- The coefficient of the binary error ratio in the class frontier. -/
def binaryCoefficient (s n : ℕ) : ℝ :=
  if parity n = 0 then 1 else 1 + ((2 * halfDegree n : ℕ) : ℝ) * (3 : ℝ) ^ s

/-- The binary class frontier, indexed by the degree. -/
def binaryFrontierClassRatio (s n : ℕ) : ℝ :=
  binaryCoefficient s n * binaryErrorClassRatio s (halfDegree n)

theorem remainderClassMomentRatio_le_frontier (s n : ℕ) :
    remainderClassMomentRatio s n ≤
      outsideFrontierClassRatio s n +
        (∑ m ∈ Finset.range n, markerKernel s n m * classMomentRatio s m) +
        binaryFrontierClassRatio s n := by
  have hdeg := MarkerDegreeForwardRow.degree_identity n
  have hp : parity n ≤ 1 := by unfold parity; omega
  have h := remainderClassMomentRatio_le s (halfDegree n) (parity n) hp
  rw [hdeg] at h
  exact h

/-! ### From the frontier estimates to the asymptotic -/

/-- The class form of `orderMoment_asymptotic_of_frontier_estimates`: the critical estimate and
forward estimates for the two frontiers give the class moments. -/
theorem classMoment_asymptotic_of_frontier_estimates (s : ℕ)
    (hcritical : ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      |criticalClassMomentRatio s n - 1| ≤ A * (2 : ℝ) ^ (-a * (n : ℝ)))
    (O : ClassForwardEstimate s (outsideFrontierClassRatio s))
    (B : ClassForwardEstimate s (binaryFrontierClassRatio s)) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      |classMoment s n / classBenchmark s n - 1| ≤ K * (2 : ℝ) ^ (-c * (n : ℝ)) := by
  obtain ⟨NM, hmarker⟩ := Filter.eventually_atTop.mp (eventually_markerRow_le s)
  obtain ⟨A, a, hA, ha, NA, hcrit⟩ := hcritical
  let N0 : ℕ := max NA (max O.threshold (max B.threshold NM))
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
  apply classMoment_asymptotic_of_recurrence s
    (scalar := fun n => O.scalar n + B.scalar n)
    (kernel := fun n m => markerKernel s n m + O.kernel n m + B.kernel n m)
    (N := N0) (c := c) (Cs := Cs) (Ck := Ck) (a := a) (A := A)
    hc hCs hCk ha hA
  · intro n hn
    exact hcrit n (by dsimp [N0] at hn; omega)
  · intro n hn m hm
    have hnO : O.threshold ≤ n := by dsimp [N0] at hn; omega
    have hnB : B.threshold ≤ n := by dsimp [N0] at hn; omega
    exact add_nonneg (add_nonneg (markerKernel_nonneg s n m) (O.kernel_nonneg n hnO m hm))
      (B.kernel_nonneg n hnB m hm)
  · intro n hn
    have hnO : O.threshold ≤ n := by dsimp [N0] at hn; omega
    have hnB : B.threshold ≤ n := by dsimp [N0] at hn; omega
    have hf := remainderClassMomentRatio_le_frontier s n
    have ho := O.recurrence n hnO
    have hb := B.recurrence n hnB
    have hsum :
        (∑ m ∈ Finset.range n,
          (markerKernel s n m + O.kernel n m + B.kernel n m) * classMomentRatio s m) =
          (∑ m ∈ Finset.range n, markerKernel s n m * classMomentRatio s m) +
          (∑ m ∈ Finset.range n, O.kernel n m * classMomentRatio s m) +
          (∑ m ∈ Finset.range n, B.kernel n m * classMomentRatio s m) := by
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

/-! ### The binary frontier at `s = 0` -/

theorem binaryCoefficient_nonneg (s n : ℕ) : 0 ≤ binaryCoefficient s n := by
  unfold binaryCoefficient
  split_ifs
  · exact zero_le_one
  · positivity

theorem binaryCoefficient_le (s n : ℕ) :
    binaryCoefficient s n ≤ (1 + 2 * (3 : ℝ) ^ s) * ((halfDegree n + 1 : ℕ) : ℝ) := by
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ s := one_le_pow₀ (by norm_num)
  have hN : (0 : ℝ) ≤ (halfDegree n : ℝ) := Nat.cast_nonneg _
  have hprod : (0 : ℝ) ≤ (3 : ℝ) ^ s * (halfDegree n : ℝ) :=
    mul_nonneg (by positivity) hN
  unfold binaryCoefficient
  push_cast
  split_ifs
  · nlinarith
  · nlinarith

/-- A coefficient of polynomial size in the half-degree, times a quantity of exponential decay in
the half-degree, decays exponentially in the degree. -/
theorem halfDegree_decay {x : ℕ → ℝ} (coef : ℕ → ℝ) {A : ℝ} (hA : 0 < A)
    (hcoef0 : ∀ n, 0 ≤ coef n)
    (hcoef : ∀ n, coef n ≤ A * ((halfDegree n + 1 : ℕ) : ℝ))
    (hx : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ N : ℕ in atTop, x N ≤ C * (2 : ℝ) ^ (-κ * (N : ℝ))) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      coef n * x (halfDegree n) ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) := by
  obtain ⟨C, κ, hC, hκ, h⟩ := hx
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp
    (h.and (eventually_shifted_natpow_mul_exponential_le 1 1 hκ))
  refine ⟨A * C * 2 * (2 : ℝ) ^ (κ / 4), κ / 4, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * N1)] with n hn
  have hhalf : N1 ≤ halfDegree n := by unfold halfDegree; omega
  obtain ⟨hxN, hpoly⟩ := hN1 (halfDegree n) hhalf
  have hpoly' : ((halfDegree n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-κ * (halfDegree n : ℝ)) ≤
      2 * (2 : ℝ) ^ (-(κ / 2) * (halfDegree n : ℝ)) := by
    simpa only [pow_one, Nat.cast_add, Nat.cast_one, one_add_one_eq_two, Nat.cast_ofNat]
      using hpoly
  have hreal : (n : ℝ) ≤ 2 * (halfDegree n : ℝ) + 1 := by
    exact_mod_cast (show n ≤ 2 * halfDegree n + 1 by unfold halfDegree; omega)
  have hhalfDecay : (2 : ℝ) ^ (-(κ / 2) * (halfDegree n : ℝ)) ≤
      (2 : ℝ) ^ (κ / 4) * (2 : ℝ) ^ (-(κ / 4) * (n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hreal hκ.le]
  calc
    coef n * x (halfDegree n) ≤ coef n * (C * (2 : ℝ) ^ (-κ * (halfDegree n : ℝ))) :=
      mul_le_mul_of_nonneg_left hxN (hcoef0 n)
    _ ≤ (A * ((halfDegree n + 1 : ℕ) : ℝ)) * (C * (2 : ℝ) ^ (-κ * (halfDegree n : ℝ))) :=
      mul_le_mul_of_nonneg_right (hcoef n) (by positivity)
    _ = A * C * (((halfDegree n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-κ * (halfDegree n : ℝ))) := by ring
    _ ≤ A * C * (2 * ((2 : ℝ) ^ (κ / 4) * (2 : ℝ) ^ (-(κ / 4) * (n : ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hpoly'.trans (mul_le_mul_of_nonneg_left hhalfDecay (by norm_num))
    _ = _ := by ring

def binaryScalar (n : ℕ) : ℝ :=
  binaryCoefficient 0 n * BinaryClassRecurrence.scalar (halfDegree n)

def binaryKernel (n m : ℕ) : ℝ :=
  binaryCoefficient 0 n * BinaryClassRecurrence.kernel (halfDegree n) m

theorem binaryKernel_nonneg (n m : ℕ) : 0 ≤ binaryKernel n m :=
  mul_nonneg (binaryCoefficient_nonneg 0 n) (BinaryClassRecurrence.kernel_nonneg _ _)

/-- The binary kernel vanishes from `2N` on, so its sums up to the degree stop at `2N`. -/
theorem sum_range_eq (n : ℕ) (a : ℕ → ℝ) :
    (∑ m ∈ Finset.range n, BinaryClassRecurrence.kernel (halfDegree n) m * a m) =
      ∑ m ∈ Finset.range (2 * halfDegree n),
        BinaryClassRecurrence.kernel (halfDegree n) m * a m := by
  have hle : 2 * halfDegree n ≤ n := by unfold halfDegree; omega
  symm
  apply Finset.sum_subset (Finset.range_mono hle)
  intro m _ hm
  rw [BinaryClassRecurrence.kernel_forward (by simpa using hm), zero_mul]

theorem binary_recurrence (n : ℕ) (hn : 2048 ≤ n) :
    binaryFrontierClassRatio 0 n ≤
      binaryScalar n + ∑ m ∈ Finset.range n, binaryKernel n m * classMomentRatio 0 m := by
  have hN : 1024 ≤ halfDegree n := by unfold halfDegree; omega
  have h := BinaryClassRecurrence.recurrence (halfDegree n) hN
  rw [← sum_range_eq] at h
  calc
    binaryFrontierClassRatio 0 n =
        binaryCoefficient 0 n * binaryErrorClassRatio 0 (halfDegree n) := rfl
    _ ≤ binaryCoefficient 0 n * (BinaryClassRecurrence.scalar (halfDegree n) +
          ∑ m ∈ Finset.range n,
            BinaryClassRecurrence.kernel (halfDegree n) m * classMomentRatio 0 m) :=
      mul_le_mul_of_nonneg_left h (binaryCoefficient_nonneg 0 n)
    _ = _ := by
      rw [mul_add, Finset.mul_sum]
      simp only [binaryScalar, binaryKernel, mul_assoc]

theorem binaryKernel_row_eq (n : ℕ) :
    (∑ m ∈ Finset.range n, binaryKernel n m) =
      binaryCoefficient 0 n * ∑ m ∈ Finset.range (2 * halfDegree n),
        BinaryClassRecurrence.kernel (halfDegree n) m := by
  have hs := sum_range_eq n (fun _ => 1)
  simp only [mul_one] at hs
  rw [← hs, Finset.mul_sum]
  rfl

/-- The binary frontier at `s = 0` has a class forward estimate. -/
noncomputable def binaryFrontierClassEstimate
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    ClassForwardEstimate 0 (binaryFrontierClassRatio 0) :=
  ClassForwardEstimate.ofDecay binaryScalar binaryKernel 2048 binaryKernel_nonneg
    binary_recurrence
    (halfDegree_decay (x := BinaryClassRecurrence.scalar) (binaryCoefficient 0)
      (A := 1 + 2 * (3 : ℝ) ^ 0) (by norm_num) (binaryCoefficient_nonneg 0)
      (binaryCoefficient_le 0) (BinaryClassRecurrence.scalar_decay hcoarse))
    (by
      obtain ⟨C, κ, hC, hκ, h⟩ := halfDegree_decay
        (x := fun N => ∑ m ∈ Finset.range (2 * N), BinaryClassRecurrence.kernel N m)
        (binaryCoefficient 0) (A := 1 + 2 * (3 : ℝ) ^ 0) (by norm_num)
        (binaryCoefficient_nonneg 0) (binaryCoefficient_le 0) BinaryClassRecurrence.kernel_decay
      refine ⟨C, κ, hC, hκ, h.mono fun n hn => ?_⟩
      rw [binaryKernel_row_eq]
      exact hn)

/-- At `s = 0`, a forward estimate for the outside frontier gives the number of conjugacy
classes of subgroups: `s̃_n = B̃_0(n) (1 + O(2^{-cn}))`. -/
theorem subgroupClassCount_asymptotic_of_outside_estimate
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (O : ClassForwardEstimate 0 (outsideFrontierClassRatio 0)) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      |(subgroupClassCount n : ℝ) / classBenchmark 0 n - 1| ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) := by
  obtain ⟨c, K, hc, hK, N₀, h⟩ := classMoment_asymptotic_of_frontier_estimates 0
    criticalClassMoment_relative_error O (binaryFrontierClassEstimate hcoarse)
  refine ⟨c, K, hc, hK, N₀, fun n hn => ?_⟩
  rw [← classMoment_zero]
  exact h n hn

end SymmetricSubgroupAsymptotics.ClassFrontierClosure

end
