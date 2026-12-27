module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassMoments
public import SymmetricSubgroupAsymptotics.Nonbinary.OrdinaryRemainderNaturality
public import SymmetricSubgroupAsymptotics.GroupTheory.OddCriticalStructure

@[expose] public section

/-!
# Almost all conjugacy classes of subgroups are critical

The class form of `AlmostAllSubgroupsCritical`, and of the fraction statements of
`CriticalSubgroupStructure` and `OddCriticalStructure`. `ClassT1` is the class count asymptotic
`s̃_n = B̃_0(n) (1 + O(2^{-cn}))`. With the critical class estimate, it shows that all but an
`O(2^{-cn})` fraction of the conjugacy classes of subgroups of `S_n` consist of critical subgroups
(`noncriticalClassCount_le_of_classT1`), and the same for every property of all critical subgroups
(`classCount_not_le_of_classT1`). For a property closed under conjugation, the fraction of
classes is the probability that a subgroup in a random class fails it.
-/

set_option autoImplicit false

noncomputable section

open Filter

namespace SymmetricSubgroupAsymptotics

/-- The class form of T1: the number of conjugacy classes of subgroups of `S_n` is
`B̃_0(n) (1 + O(2^{-cn}))`. -/
def ClassT1 : Prop :=
  ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    |(subgroupClassCount n : ℝ) / classBenchmark 0 n - 1| ≤ K * (2 : ℝ) ^ (-c * (n : ℝ))

/-- The classes of noncritical subgroups number the class sum of the noncritical subgroups. -/
theorem noncriticalClasses_card_eq (n : ℕ) :
    (Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦
        ¬ IsCriticalSubgroup n H)) : ℝ) = remainderClassMoment 0 n := by
  have h := familyClassSum_zero_eq
    (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ ¬ IsCriticalSubgroup n H)
    (fun σ H hH ↦ (not_congr (isCriticalSubgroup_relabel_iff n σ H)).mpr hH)
  rw [← h]
  rfl

/-- If the class form of T1 holds, then all but an `O(2^{-cn})` fraction of the conjugacy classes
of subgroups of `S_n` consist of critical subgroups. -/
theorem noncriticalClassCount_le_of_classT1 (hT : ClassT1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦
          ¬ IsCriticalSubgroup n H)) : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupClassCount n := by
  obtain ⟨c, K, hc, hK, N1, hT⟩ := hT
  obtain ⟨A, a, hA, ha, NA, hcrit⟩ := criticalClassMoment_relative_error
  set d : ℝ := min c a with hd
  have hd0 : 0 < d := lt_min hc ha
  -- eventually `K · 2^{-cn} ≤ 1/2`, so that `s̃_n ≥ B̃_0(n) / 2`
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
  have hL : 0 < classBenchmark 0 n := classBenchmark_pos 0 n
  have hS := hT n hn1
  have hC := hcrit n hnA
  unfold criticalClassMomentRatio at hC
  have hsmall : K * (2 : ℝ) ^ (-c * (n : ℝ)) < 1 / 2 := by
    rw [hpow]; exact hN2 n hn2
  have hpc : (2 : ℝ) ^ (-c * (n : ℝ)) ≤ (2 : ℝ) ^ (-d * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [min_le_left c a])
  have hpa : (2 : ℝ) ^ (-a * (n : ℝ)) ≤ (2 : ℝ) ^ (-d * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [min_le_right c a])
  have hpart : (subgroupClassCount n : ℝ) =
      criticalClassMoment 0 n + remainderClassMoment 0 n := by
    rw [← classMoment_zero, classMoment_partition]
  rw [noncriticalClasses_card_eq]
  set s : ℝ := (subgroupClassCount n : ℝ) / classBenchmark 0 n with hs
  set r : ℝ := criticalClassMoment 0 n / classBenchmark 0 n with hr
  set q : ℝ := remainderClassMoment 0 n / classBenchmark 0 n with hq
  have hsrq : s = r + q := by rw [hs, hr, hq, hpart, add_div]
  have hqle : q ≤ (K + A) * (2 : ℝ) ^ (-d * (n : ℝ)) := by
    have h1 := (abs_le.mp hS).2
    have h2 := (abs_le.mp hC).1
    have hK' := mul_le_mul_of_nonneg_left hpc hK.le
    have hA' := mul_le_mul_of_nonneg_left hpa hA.le
    nlinarith
  have hshalf : 1 / 2 ≤ s := by linarith [(abs_le.mp hS).1]
  have hcount : remainderClassMoment 0 n = q * classBenchmark 0 n := by
    rw [hq]; field_simp
  have hsub : (subgroupClassCount n : ℝ) = s * classBenchmark 0 n := by
    rw [hs]; field_simp
  rw [hcount, hsub]
  calc q * classBenchmark 0 n ≤ (K + A) * (2 : ℝ) ^ (-d * (n : ℝ)) * classBenchmark 0 n :=
        mul_le_mul_of_nonneg_right hqle hL.le
    _ = 2 * (K + A) * (2 : ℝ) ^ (-d * (n : ℝ)) * ((1 / 2) * classBenchmark 0 n) := by ring
    _ ≤ 2 * (K + A) * (2 : ℝ) ^ (-d * (n : ℝ)) * (s * classBenchmark 0 n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hshalf hL.le) (by positivity)

/-- If the class form of T1 holds, then every property of all critical subgroups holds for all
but an `O(2^{-cn})` fraction of the conjugacy classes of subgroups of `S_n`. -/
theorem classCount_not_le_of_classT1 (hT : ClassT1)
    (P : ∀ n : ℕ, Subgroup (Equiv.Perm (Fin n)) → Prop)
    (hP : ∀ n H, IsCriticalSubgroup n H → P n H) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ ¬ P n H)) : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupClassCount n := by
  obtain ⟨c, K, hc, hK, N, h⟩ := noncriticalClassCount_le_of_classT1 hT
  refine ⟨c, K, hc, hK, N, fun n hn ↦ le_trans ?_ (h n hn)⟩
  have hsub : familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ ¬ P n H) ⊆
      familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ ¬ IsCriticalSubgroup n H) := by
    rintro _ ⟨H, hH, rfl⟩
    exact ⟨H, fun hcrit ↦ hH (hP n H hcrit), rfl⟩
  exact_mod_cast Nat.card_mono (Set.toFinite _) hsub

/-- If the class form of T1 holds, then all but an `O(2^{-cn})` fraction of the conjugacy classes
of subgroups of `S_n` consist of subgroups with all orbits of length at most 8. -/
theorem classCount_orbit_gt_eight_le_of_classT1 (hT : ClassT1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦
          ∃ x : Fin n, 8 < (MulAction.orbit H x).ncard)) : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupClassCount n := by
  obtain ⟨c, K, hc, hK, N, h⟩ := classCount_not_le_of_classT1 hT
    (fun n H ↦ ∀ x : Fin n, (MulAction.orbit H x).ncard ≤ 8)
    (fun n H hH x ↦ hH.orbit_ncard_le_eight x)
  refine ⟨c, K, hc, hK, N, fun n hn ↦ ?_⟩
  have hset : familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦
        ∃ x : Fin n, 8 < (MulAction.orbit H x).ncard) =
      familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦
        ¬ ∀ x : Fin n, (MulAction.orbit H x).ncard ≤ 8) := by
    congr 1
    funext H
    simp only [not_forall, not_le]
  rw [hset]
  exact h n hn

/-- If the class form of T1 holds, then for even `n` all but an `O(2^{-cn})` fraction of the
conjugacy classes of subgroups of `S_n` consist of 2-groups. -/
theorem classCount_not_isPGroup_two_le_of_classT1 (hT : ClassT1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      (Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦
          ¬ IsPGroup 2 H)) : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupClassCount n := by
  obtain ⟨c, K, hc, hK, N, h⟩ := classCount_not_le_of_classT1 hT
    (fun n H ↦ Even n → IsPGroup 2 H) (fun n H hH hn ↦ hH.isPGroup_two hn)
  refine ⟨c, K, hc, hK, N, fun n hn he ↦ ?_⟩
  have hset : familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ ¬ IsPGroup 2 H) =
      familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ ¬ (Even n → IsPGroup 2 H)) := by
    congr 1
    funext H
    simp [he]
  rw [hset]
  exact h n hn

/-- If the class form of T1 holds, then all but an `O(2^{-cn})` fraction of the conjugacy classes
of subgroups of `S_n` consist of 2-groups or of groups with a nilpotent normal subgroup of
index 2. -/
theorem classCount_not_isPGroup_two_or_nilpotent_le_of_classT1 (hT : ClassT1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ ¬ (IsPGroup 2 H ∨
          ∃ M : Subgroup H, M.Normal ∧ M.index = 2 ∧ Group.IsNilpotent M))) : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupClassCount n :=
  classCount_not_le_of_classT1 hT
    (fun n H ↦ IsPGroup 2 H ∨ ∃ M : Subgroup H, M.Normal ∧ M.index = 2 ∧ Group.IsNilpotent M)
    (fun n H hH ↦ hH.isPGroup_two_or_nilpotent)

/-- If the class form of T1 holds, then all but an `O(2^{-cn})` fraction of the conjugacy classes
of subgroups of `S_n` consist of 2-groups or of semidirect products `A ⋊ P` of a normal subgroup
`A` of order 3 and a 2-group `P`, in which some element of `P` inverts `A`. -/
theorem classCount_not_isPGroup_two_or_isInversionSemidirect_le_of_classT1 (hT : ClassT1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦
          ¬ (IsPGroup 2 H ∨ IsInversionSemidirect H))) : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupClassCount n :=
  classCount_not_le_of_classT1 hT (fun n H ↦ IsPGroup 2 H ∨ IsInversionSemidirect H)
    (fun n H hH ↦ hH.isPGroup_two_or_isInversionSemidirect)

end SymmetricSubgroupAsymptotics
