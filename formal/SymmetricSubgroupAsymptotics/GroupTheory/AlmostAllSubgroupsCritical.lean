module

public import SymmetricSubgroupAsymptotics.GroupTheory.OrdinaryRemainderAssembly

@[expose] public section

/-!
# Critical subgroups

A subgroup `H` of `S_n` is critical (`IsCriticalSubgroup n H`) when it acts on each of its orbits
as one of the four critical actions `C₂`, `V₄`, `D₈` and `2^{1+4}_+`, except, for odd `n`, one
orbit that is a fixed point or an orbit of length 3 on which `H` acts as `S₃`.

`criticalSubgroupCount_relative_error` shows that the number of critical subgroups is
`(1 + O(2^{-cn})) · exactBenchmark n`, and needs no further hypothesis.
`noncriticalSubgroupCount_le_of_T1` deduces from T1 that all but an `O(2^{-cn})` fraction of the
subgroups of `S_n` are critical, and `card_not_le_of_T1` does the same for any property of all
critical subgroups.
-/

set_option autoImplicit false

noncomputable section

open Filter

namespace SymmetricSubgroupAsymptotics

/-- The number of critical subgroups of `S_n` is `(1 + O(2^{-cn})) · exactBenchmark n`. -/
theorem criticalSubgroupCount_relative_error :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // IsCriticalSubgroup n H} : ℝ) /
          exactBenchmark n - 1| ≤ K * (2 : ℝ) ^ (-c * (n : ℝ)) := by
  obtain ⟨K, hK, N, -, h⟩ := criticalSubgroups_relative_error
  refine ⟨1 / 96, K, by norm_num, hK, N, fun n hn ↦ ?_⟩
  rw [← Nat.card_congr (criticalSubgroupsEquivLiteral n)]
  have hexp : -(1 / 96 : ℝ) * (n : ℝ) = -(n : ℝ) / 96 := by ring
  rw [hexp]
  exact h n hn

/-- If T1 holds, then all but an `O(2^{-cn})` fraction of the subgroups of `S_n` are critical. -/
theorem noncriticalSubgroupCount_le_of_T1 (hT1 : T1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ IsCriticalSubgroup n H} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupCount n := by
  obtain ⟨c, K, hc, hK, N1, -, hT⟩ := hT1
  obtain ⟨A, hA, NA, -, hcrit⟩ := criticalSubgroups_relative_error
  set d : ℝ := min c (1 / 96) with hd
  have hd0 : 0 < d := lt_min hc (by norm_num)
  -- eventually `K · 2^{-cn} ≤ 1/2`, so that `s_n ≥ exactBenchmark n / 2`
  have hq0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-c) := by positivity
  have hq1 : (2 : ℝ) ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hpow : ∀ n : ℕ, (2 : ℝ) ^ (-c * (n : ℝ)) = ((2 : ℝ) ^ (-c)) ^ n := by
    intro n
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hlim : Tendsto (fun n : ℕ ↦ K * ((2 : ℝ) ^ (-c)) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul K
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨d, 2 * (K + A), hd0, by positivity, max N1 (max NA N2), fun n hn ↦ ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hnA : NA ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hL : 0 < exactBenchmark n := exactBenchmark_pos n
  -- the three ratios to `exactBenchmark n`
  have hS := hT n hn1
  have hC := hcrit n hnA
  have hsmall : K * (2 : ℝ) ^ (-c * (n : ℝ)) < 1 / 2 := by
    rw [hpow]; exact hN2 n hn2
  have hpc : (2 : ℝ) ^ (-c * (n : ℝ)) ≤ (2 : ℝ) ^ (-d * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith [min_le_left c (1 / 96)])
  have hpa : (2 : ℝ) ^ (-(n : ℝ) / 96) ≤ (2 : ℝ) ^ (-d * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith [min_le_right c (1 / 96)])
  have hpart := ordinarySubgroupRatio_partition n
  unfold ordinarySubgroupRatio ordinaryCriticalRatio ordinaryRemainderRatio at hpart
  set s : ℝ := (subgroupCount n : ℝ) / exactBenchmark n with hs
  set r : ℝ := (Nat.card (CriticalSubgroups n) : ℝ) / exactBenchmark n with hr
  set q : ℝ := (Nat.card (OrdinaryRemainderSubgroups n) : ℝ) / exactBenchmark n with hq
  have hqle : q ≤ (K + A) * (2 : ℝ) ^ (-d * (n : ℝ)) := by
    have h1 := (abs_le.mp hS).2
    have h2 := (abs_le.mp hC).1
    have hK' := mul_le_mul_of_nonneg_left hpc hK.le
    have hA' := mul_le_mul_of_nonneg_left hpa hA.le
    nlinarith
  have hshalf : 1 / 2 ≤ s := by linarith [(abs_le.mp hS).1]
  have hcount : (Nat.card (OrdinaryRemainderSubgroups n) : ℝ) = q * exactBenchmark n := by
    rw [hq]; field_simp
  have hsub : (subgroupCount n : ℝ) = s * exactBenchmark n := by
    rw [hs]; field_simp
  change (Nat.card (OrdinaryRemainderSubgroups n) : ℝ) ≤ _
  rw [hcount, hsub]
  have hE : 0 ≤ (2 : ℝ) ^ (-d * (n : ℝ)) := by positivity
  have hKA : 0 ≤ (K + A) * (2 : ℝ) ^ (-d * (n : ℝ)) := by positivity
  calc q * exactBenchmark n ≤ (K + A) * (2 : ℝ) ^ (-d * (n : ℝ)) * exactBenchmark n :=
        mul_le_mul_of_nonneg_right hqle hL.le
    _ = 2 * (K + A) * (2 : ℝ) ^ (-d * (n : ℝ)) * ((1 / 2) * exactBenchmark n) := by ring
    _ ≤ 2 * (K + A) * (2 : ℝ) ^ (-d * (n : ℝ)) * (s * exactBenchmark n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hshalf hL.le) (by positivity)

/-- If T1 holds, then every property of all critical subgroups holds for all but an
`O(2^{-cn})` fraction of the subgroups of `S_n`. -/
theorem card_not_le_of_T1 (hT1 : T1) (P : ∀ n : ℕ, Subgroup (Equiv.Perm (Fin n)) → Prop)
    (hP : ∀ n H, IsCriticalSubgroup n H → P n H) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ P n H} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupCount n := by
  obtain ⟨c, K, hc, hK, N, h⟩ := noncriticalSubgroupCount_le_of_T1 hT1
  refine ⟨c, K, hc, hK, N, fun n hn ↦ le_trans ?_ (h n hn)⟩
  have hle := Nat.card_le_card_of_injective
    (fun H : {H : Subgroup (Equiv.Perm (Fin n)) // ¬ P n H} ↦
      (⟨H.1, fun hH ↦ H.2 (hP n H.1 hH)⟩ :
        {H : Subgroup (Equiv.Perm (Fin n)) // ¬ IsCriticalSubgroup n H}))
    (fun a b hab ↦ Subtype.ext
      (congrArg (fun x : {H : Subgroup (Equiv.Perm (Fin n)) // ¬ IsCriticalSubgroup n H} ↦ x.1)
        hab))
  exact_mod_cast hle

end SymmetricSubgroupAsymptotics
