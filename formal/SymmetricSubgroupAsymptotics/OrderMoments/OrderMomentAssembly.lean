module

public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedBenchmark
public import SymmetricSubgroupAsymptotics.GroupTheory.OrdinaryRemainderAssembly

@[expose] public section

/-!
# From a weighted recurrence to the order moments

`orderMoment s n` is the sum of `|H|^s` over the subgroups `H` of `S_n`. It splits into the
critical subgroups and the remainder, exactly as the count does (`orderMoment_partition`).
If the critical part is `B_s(n)(1 + O(2^{-an}))` and the remainder satisfies a backward
recurrence with exponentially small scalar and row sums, then
`orderMoment s n = B_s(n)(1 + O(2^{-cn}))` (`orderMoment_asymptotic_of_recurrence`).
The proof is that of `T1_of_ordinaryRemainder_recurrence`, with the same generic
recurrence lemmas.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-- The sum of `|H|^s` over the subgroups `H` of `S_n`. -/
def orderMoment (s n : ℕ) : ℝ :=
  ∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), (Nat.card H : ℝ) ^ s

/-- The sum of `|H|^s` over the critical subgroups of `S_n`. -/
def criticalOrderMoment (s n : ℕ) : ℝ :=
  ∑ᶠ H : {H : Subgroup (Equiv.Perm (Fin n)) // IsCriticalSubgroup n H}, (Nat.card H.1 : ℝ) ^ s

/-- The sum of `|H|^s` over the other subgroups of `S_n`. -/
def remainderOrderMoment (s n : ℕ) : ℝ :=
  ∑ᶠ H : OrdinaryRemainderSubgroups n, (Nat.card H.1 : ℝ) ^ s

theorem orderMoment_partition (s n : ℕ) :
    orderMoment s n = criticalOrderMoment s n + remainderOrderMoment s n := by
  classical
  letI : Fintype (Subgroup (Equiv.Perm (Fin n))) := Fintype.ofFinite _
  unfold orderMoment criticalOrderMoment remainderOrderMoment OrdinaryRemainderSubgroups
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact (Fintype.sum_subtype_add_sum_subtype (IsCriticalSubgroup n)
    (fun H : Subgroup (Equiv.Perm (Fin n)) => (Nat.card H : ℝ) ^ s)).symm

theorem criticalOrderMoment_nonneg (s n : ℕ) : 0 ≤ criticalOrderMoment s n :=
  finsum_nonneg fun _ => by positivity

theorem remainderOrderMoment_nonneg (s n : ℕ) : 0 ≤ remainderOrderMoment s n :=
  finsum_nonneg fun _ => by positivity

def orderMomentRatio (s n : ℕ) : ℝ := orderMoment s n / weightedBenchmark s n

def criticalOrderMomentRatio (s n : ℕ) : ℝ :=
  criticalOrderMoment s n / weightedBenchmark s n

def remainderOrderMomentRatio (s n : ℕ) : ℝ :=
  remainderOrderMoment s n / weightedBenchmark s n

theorem orderMomentRatio_partition (s n : ℕ) :
    orderMomentRatio s n = criticalOrderMomentRatio s n + remainderOrderMomentRatio s n := by
  unfold orderMomentRatio criticalOrderMomentRatio remainderOrderMomentRatio
  rw [orderMoment_partition, add_div]

theorem remainderOrderMomentRatio_nonneg (s n : ℕ) : 0 ≤ remainderOrderMomentRatio s n :=
  div_nonneg (remainderOrderMoment_nonneg s n) (weightedBenchmark_pos s n).le

theorem orderMomentRatio_nonneg (s n : ℕ) : 0 ≤ orderMomentRatio s n := by
  rw [orderMomentRatio_partition]
  exact add_nonneg (div_nonneg (criticalOrderMoment_nonneg s n) (weightedBenchmark_pos s n).le)
    (remainderOrderMomentRatio_nonneg s n)

/-- The weighted analogue of `T1_of_ordinaryRemainder_recurrence`. The critical estimate,
the recurrence, and its exponential scalar and row bounds are the inputs. -/
theorem orderMoment_asymptotic_of_recurrence (s : ℕ)
    {scalar : ℕ → ℝ} {kernel : ℕ → ℕ → ℝ} {N : ℕ} {c Cs Ck a A : ℝ}
    (hc : 0 < c) (hCs : 0 < Cs) (hCk : 0 ≤ Ck) (ha : 0 < a) (hA : 0 < A)
    (hcritical : ∀ n, N ≤ n →
      |criticalOrderMomentRatio s n - 1| ≤ A * (2 : ℝ) ^ (-a * (n : ℝ)))
    (hkernel : ∀ n, N ≤ n → ∀ m ∈ Finset.range n, 0 ≤ kernel n m)
    (hrecurrence : ∀ n, N ≤ n → remainderOrderMomentRatio s n ≤
      scalar n + ∑ m ∈ Finset.range n, kernel n m * orderMomentRatio s m)
    (hscalar : ∀ n, N ≤ n → scalar n ≤ Cs * (2 : ℝ) ^ (-c * (n : ℝ)))
    (hrow : ∀ n, N ≤ n →
      (∑ m ∈ Finset.range n, kernel n m) ≤ Ck * (2 : ℝ) ^ (-c * (n : ℝ))) :
    ∃ c' K : ℝ, 0 < c' ∧ 0 < K ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      |orderMoment s n / weightedBenchmark s n - 1| ≤ K * (2 : ℝ) ^ (-c' * (n : ℝ)) := by
  have hpow : ∀ b : ℝ, 0 < b → ∀ n : ℕ, (2 : ℝ) ^ (-b * (n : ℝ)) ≤ 1 := by
    intro b hb n
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hscalarBound : ∀ n, N ≤ n → scalar n ≤ Cs := by
    intro n hn
    have h1 := hpow c hc n
    have h2 := hscalar n hn
    nlinarith
  have hcriticalBound : ∀ n, N ≤ n → criticalOrderMomentRatio s n ≤ 1 + A := by
    intro n hn
    have h1 := (abs_le.mp (hcritical n hn)).2
    have h2 := hpow a ha n
    nlinarith
  obtain ⟨NE, hdecay⟩ :=
    Filter.eventually_atTop.mp (eventually_exponential_le_inv_rpow hc 1)
  let NC : ℕ := max N (max NE (max 1 ⌈2 * Ck⌉₊))
  have hN : N ≤ NC := le_max_left _ _
  have hNE : NE ≤ NC := (le_max_left NE _).trans (le_max_right N _)
  have hlarge : max 1 ⌈2 * Ck⌉₊ ≤ NC :=
    (le_max_right NE _).trans (le_max_right N _)
  have hcontract : ∀ n, NC ≤ n → (∑ m ∈ Finset.range n, kernel n m) ≤ (1 / 2 : ℝ) := by
    intro n hn
    have hnlarge := hlarge.trans hn
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hnlarge
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hnC : 2 * Ck ≤ (n : ℝ) := (Nat.le_ceil (2 * Ck)).trans
      (by exact_mod_cast (le_max_right _ _).trans hnlarge)
    have he := hdecay n (hNE.trans hn)
    rw [Real.rpow_one] at he
    apply (hrow n (hN.trans hn)).trans
      ((mul_le_mul_of_nonneg_left he hCk).trans ?_)
    rw [mul_one_div]
    exact (div_le_iff₀ hnpos).mpr (by linarith)
  have hbounded := bounded_of_eventual_row_contraction
    (a := orderMomentRatio s) (forcing := fun n => criticalOrderMomentRatio s n + scalar n)
    (N := NC) (B := 1 + A + Cs) (q := (1 / 2 : ℝ)) (orderMomentRatio_nonneg s)
    (by linarith) (by norm_num) (fun n hn => hkernel n (hN.trans hn))
    (fun n hn => by
      have h1 := hcriticalBound n (hN.trans hn)
      have h2 := hscalarBound n (hN.trans hn)
      change criticalOrderMomentRatio s n + scalar n ≤ 1 + A + Cs
      linarith)
    hcontract
    (fun n hn => by
      rw [orderMomentRatio_partition]
      linarith [hrecurrence n (hN.trans hn)])
  obtain ⟨c', K, hc', hK, herror⟩ := exponential_error_of_bounded_targets
    hc hCs hCk hbounded hkernel hrecurrence hscalar hrow
  refine ⟨min c' a, A + K, lt_min hc' ha, by positivity, N, ?_⟩
  intro n hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpa : (2 : ℝ) ^ (-a * (n : ℝ)) ≤ (2 : ℝ) ^ (-min c' a * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith [min_le_right c' a])
  have hpc : (2 : ℝ) ^ (-c' * (n : ℝ)) ≤ (2 : ℝ) ^ (-min c' a * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith [min_le_left c' a])
  change |orderMomentRatio s n - 1| ≤ _
  calc
    |orderMomentRatio s n - 1| =
        |(criticalOrderMomentRatio s n - 1) + remainderOrderMomentRatio s n| := by
      rw [orderMomentRatio_partition]
      congr 1
      ring
    _ ≤ |criticalOrderMomentRatio s n - 1| + |remainderOrderMomentRatio s n| :=
      abs_add_le _ _
    _ = |criticalOrderMomentRatio s n - 1| + remainderOrderMomentRatio s n := by
      rw [abs_of_nonneg (remainderOrderMomentRatio_nonneg s n)]
    _ ≤ A * (2 : ℝ) ^ (-a * (n : ℝ)) + K * (2 : ℝ) ^ (-c' * (n : ℝ)) :=
      add_le_add (hcritical n hn) (herror n hn)
    _ ≤ A * (2 : ℝ) ^ (-min c' a * (n : ℝ)) + K * (2 : ℝ) ^ (-min c' a * (n : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hpa hA.le)
        (mul_le_mul_of_nonneg_left hpc hK.le)
    _ = (A + K) * (2 : ℝ) ^ (-min c' a * (n : ℝ)) := by ring

end SymmetricSubgroupAsymptotics.OrderMoments

end
