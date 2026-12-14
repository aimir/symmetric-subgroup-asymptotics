import SymmetricSubgroupAsymptotics.Primitive.StrongClassBoundPrimitiveReduction
import SymmetricSubgroupAsymptotics.Primitive.RestrictedPartitionFiniteNinetyNineTableData
import SymmetricSubgroupAsymptotics.Primitive.PartitionGeometricCoefficientBound

/-! Numerical sources of the budget for primitive groups. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.PrimitiveBudgetNumerics
open StrongClassBoundPrimitiveReduction

theorem budget_mono {n k l : ℕ} (h : k ≤ l) (hl : Budget n l) : Budget n k :=
  ⟨fun h8 => (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h 3)).trans (hl.1 h8),
    fun h9 => (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) 3)).trans (hl.2 h9)⟩

/-- A budget at one degree gives it at all larger degrees, for degrees at least nine. -/
theorem wide_mono {n m k : ℕ} (hnm : n ≤ m) (h : (k + 2) ^ 3 * 8 ^ n ≤ 8 * 25 ^ n) :
    (k + 2) ^ 3 * 8 ^ m ≤ 8 * 25 ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide) d)

theorem budget_of_le {n m k : ℕ} (hnm : n ≤ m) (hn : 5 ≤ n) (h : Budget n k) : Budget m k := by
  refine ⟨fun h8 => (h.1 (hnm.trans h8)).trans (Nat.pow_le_pow_right (by decide) hnm), fun _ => ?_⟩
  exact wide_mono hnm (wide_of_budget hn h)

/-- The class gap over blocks of size two contains the budget. -/
theorem budget_of_gap {n k : ℕ} (hn : 9 ≤ n) (hk : 1 ≤ k) (h : (2 ^ n * k) ^ 3 ≤ 5 ^ (2 * n - 1)) :
    Budget n k := by
  refine ⟨fun h8 => absurd h8 (by omega), fun _ => ?_⟩
  have e1 : (2 ^ n * k) ^ 3 = k ^ 3 * 8 ^ n := by
    rw [mul_pow, ← pow_mul, mul_comm n 3, pow_mul, mul_comm]; norm_num
  have e2 : 25 ^ n = 5 * 5 ^ (2 * n - 1) := by
    rw [← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega, pow_mul]; norm_num
  have h1 : (k + 2) ^ 3 ≤ 27 * k ^ 3 := by
    calc (k + 2) ^ 3 ≤ (3 * k) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 27 * k ^ 3 := by rw [mul_pow]; norm_num
  have h2 := Nat.mul_le_mul_right (8 ^ n) h1
  rw [e1] at h
  rw [e2]
  have e3 : 27 * k ^ 3 * 8 ^ n = 27 * (k ^ 3 * 8 ^ n) := by ring
  omega

theorem budget_of_gap_two {n k : ℕ} (hn : 9 ≤ n) (hk : 1 ≤ k) (h : (2 ^ n * k) ^ 3 ≤ 5 ^ (2 * n - 2)) :
    Budget n k :=
  budget_of_gap hn hk (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))

/-- The scaled packets of the Lie-type families contain the budget. -/
theorem budget_of_packet {n k : ℕ} (hk : 1 ≤ k) (h : 25 * k ^ 3 ≤ 3 ^ n) : Budget n k := by
  constructor
  · intro _
    have := Nat.pow_le_pow_left (show 3 ≤ 5 by decide) n
    omega
  · intro _
    have h1 : (k + 2) ^ 3 ≤ 27 * k ^ 3 := by
      calc (k + 2) ^ 3 ≤ (3 * k) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = 27 * k ^ 3 := by rw [mul_pow]; norm_num
    have h2 : 3 ^ n * 8 ^ n ≤ 25 ^ n := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) n
    have h3 : (k + 2) ^ 3 ≤ 8 * 3 ^ n := by omega
    calc (k + 2) ^ 3 * 8 ^ n ≤ 8 * 3 ^ n * 8 ^ n := Nat.mul_le_mul_right _ h3
      _ = 8 * (3 ^ n * 8 ^ n) := by ring
      _ ≤ 8 * 25 ^ n := Nat.mul_le_mul_left 8 h2

theorem cube_le_of_packet {n k : ℕ} (h : 25 * k ^ 3 ≤ 3 ^ n) : k ^ 3 ≤ 5 ^ (n + 1) := by
  have h1 := Nat.pow_le_pow_left (show 3 ≤ 5 by decide) n
  have h2 := Nat.pow_le_pow_right (show 0 < 5 by decide) (Nat.le_succ n)
  simp only [Nat.succ_eq_add_one] at h2
  omega

open RestrictedPartitionFiniteNinetyNineTableData in
theorem table_seed : ∀ j : Fin 92,
    (entry (j.val + 8) (j.val + 8) + 1) ^ 3 * 8 ^ (j.val + 8 + 1) ≤ 25 ^ (j.val + 8 + 1) := by
  decide +kernel

theorem tail_seed {m : ℕ} (hm : 100 ≤ m) : 65 ^ 3 * 8 * (2744 ^ m) ≤ 25 * 3125 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m _ ih => rw [pow_succ, pow_succ]; omega

/-- The partition numbers against the budget, one degree above. -/
theorem partition_seed {m : ℕ} (hm : 8 ≤ m) :
    (Nat.card (Nat.Partition m) + 1) ^ 3 * 8 ^ (m + 1) ≤ 25 ^ (m + 1) := by
  by_cases h : m ≤ 99
  · rw [RestrictedPartitionFiniteNinetyNineTableData.partition_card_eq_entry m h]
    have h1 := table_seed ⟨m - 8, by omega⟩
    simpa only [Nat.sub_add_cancel hm] using! h1
  · have h100 : 100 ≤ m := by omega
    have hp := PartitionGeometricCoefficientBound.partition_card_mul_five_pow_le m
    set p := Nat.card (Nat.Partition m)
    have h57 : 5 ^ m ≤ 7 ^ m := Nat.pow_le_pow_left (by decide) m
    have h1 : (p + 1) * 5 ^ m ≤ 65 * 7 ^ m := by rw [Nat.add_mul, one_mul]; omega
    have h2 := Nat.pow_le_pow_left h1 3
    have e1 : ((p + 1) * 5 ^ m) ^ 3 = (p + 1) ^ 3 * 125 ^ m := by
      rw [mul_pow, ← pow_mul, mul_comm m 3, pow_mul]; norm_num
    have e2 : (65 * 7 ^ m) ^ 3 = 65 ^ 3 * 343 ^ m := by
      rw [mul_pow, ← pow_mul, mul_comm m 3, pow_mul]; norm_num
    rw [e1, e2] at h2
    refine Nat.le_of_mul_le_mul_right (c := 125 ^ m) ?_ (by positivity)
    calc (p + 1) ^ 3 * 8 ^ (m + 1) * 125 ^ m = (p + 1) ^ 3 * 125 ^ m * 8 * 8 ^ m := by rw [pow_succ]; ring
      _ ≤ 65 ^ 3 * 343 ^ m * 8 * 8 ^ m := by gcongr
      _ = 65 ^ 3 * 8 * (343 * 8) ^ m := by rw [mul_pow]; ring
      _ ≤ 25 * 3125 ^ m := tail_seed h100
      _ = 25 ^ (m + 1) * 125 ^ m := by
        rw [pow_succ, show (3125 : ℕ) = 25 * 125 by norm_num, mul_pow]; ring

theorem partition_small : Nat.card (Nat.Partition 5) = 7 ∧ Nat.card (Nat.Partition 6) = 11 ∧
    Nat.card (Nat.Partition 7) = 15 ∧ Nat.card (Nat.Partition 8) = 22 := by
  open RestrictedPartitionFiniteNinetyNineTableData in
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partition_card_eq_entry 5 (by decide)]; decide +kernel
  · rw [partition_card_eq_entry 6 (by decide)]; decide +kernel
  · rw [partition_card_eq_entry 7 (by decide)]; decide +kernel
  · rw [partition_card_eq_entry 8 (by decide)]; decide +kernel

/-- Natural degree: `A_m` and `S_m` on `m` points. -/
theorem natural_budget {m : ℕ} (hm : 5 ≤ m) : Budget m (Nat.card (Nat.Partition m)) := by
  obtain ⟨h5, h6, h7, h8⟩ := partition_small
  constructor
  · intro h
    have : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rw [h5]; decide
    · rw [h6]; decide
    · rw [h7]; decide
    · rw [h8]; decide
  · intro h9
    have hs := partition_seed (show 8 ≤ m by omega)
    have hp : 1 ≤ Nat.card (Nat.Partition m) := Nat.card_pos
    set p := Nat.card (Nat.Partition m)
    by_cases h3 : 3 ≤ p
    · have h1 : 64 * (p + 2) ^ 3 ≤ 125 * (p + 1) ^ 3 := by
        calc 64 * (p + 2) ^ 3 = (4 * (p + 2)) ^ 3 := by rw [mul_pow]; norm_num
          _ ≤ (5 * (p + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          _ = 125 * (p + 1) ^ 3 := by rw [mul_pow]; norm_num
      have h2 := Nat.mul_le_mul_right (8 ^ m) h1
      rw [pow_succ 8 m, pow_succ 25 m] at hs
      have e1 : (p + 1) ^ 3 * (8 ^ m * 8) = 8 * ((p + 1) ^ 3 * 8 ^ m) := by ring
      have e2 : 64 * (p + 2) ^ 3 * 8 ^ m = 64 * ((p + 2) ^ 3 * 8 ^ m) := by ring
      have e3 : 125 * (p + 1) ^ 3 * 8 ^ m = 125 * ((p + 1) ^ 3 * 8 ^ m) := by ring
      omega
    · have h1 : (p + 2) ^ 3 ≤ 64 := (Nat.pow_le_pow_left (show p + 2 ≤ 4 by omega) 3).trans (by decide)
      have h2 : 8 * 8 ^ m ≤ 25 ^ m := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h9
        rw [pow_add, pow_add, ← mul_assoc]
        exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) d)
      have h4 := Nat.mul_le_mul_right (8 ^ m) h1
      omega

/-- Other degrees of `A_m`, `m ≥ 7`: twice the partition number. -/
theorem nonnatural_budget {m n : ℕ} (hm : 7 ≤ m) (hn : m + 1 ≤ n) :
    Budget n (2 * Nat.card (Nat.Partition m)) := by
  by_cases h7 : m = 7
  · subst h7
    refine budget_of_le hn (by decide) ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    rw [partition_small.2.2.1]; decide
  · refine budget_of_le hn (by omega) ⟨fun h => absurd h (by omega), fun _ => ?_⟩
    have hs := partition_seed (show 8 ≤ m by omega)
    set p := Nat.card (Nat.Partition m)
    have e1 : (2 * p + 2) ^ 3 * 8 ^ (m + 1) = 8 * ((p + 1) ^ 3 * 8 ^ (m + 1)) := by ring
    rw [e1]
    exact Nat.mul_le_mul_left 8 hs

theorem partition_cube_le {m : ℕ} (hm : 7 ≤ m) : (2 * Nat.card (Nat.Partition m)) ^ 3 ≤ 5 ^ (m + 1) := by
  have h := strong_of_budget (nonnatural_budget hm le_rfl)
  omega

end SymmetricSubgroupAsymptotics.PrimitiveBudgetNumerics
