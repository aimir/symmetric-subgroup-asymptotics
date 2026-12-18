module

public import SymmetricSubgroupAsymptotics.Analysis.SubgroupCountLogarithm
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.GroupAction.ConjAct

@[expose] public section

/-!
# The number of conjugacy classes of subgroups

`subgroupConjClassCount n` is the number of conjugacy classes of subgroups of `S_n`. Each class
has at most `n!` members, so `s_n ≤ n! · subgroupConjClassCount n`
(`subgroupCount_le_factorial_mul_subgroupConjClassCount`). With T3 this gives
`log₂ (subgroupConjClassCount n) ≥ n²/16 - (1/8) n log₂ n - O(n)`
(`logb_subgroupConjClassCount_ge_of_T3`).
-/

set_option autoImplicit false

noncomputable section

open scoped Pointwise

namespace SymmetricSubgroupAsymptotics

/-- The number of conjugacy classes of subgroups of `S_n`, that is, of orbits of `S_n` acting on
its subgroups by conjugation. -/
def subgroupConjClassCount (n : ℕ) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (ConjAct (Equiv.Perm (Fin n)))
    (Subgroup (Equiv.Perm (Fin n))))

theorem subgroupConjClassCount_pos (n : ℕ) : 0 < subgroupConjClassCount n := by
  haveI : Nonempty (MulAction.orbitRel.Quotient (ConjAct (Equiv.Perm (Fin n)))
      (Subgroup (Equiv.Perm (Fin n)))) :=
    ⟨Quotient.mk (MulAction.orbitRel _ _) ⊥⟩
  exact Nat.card_pos

/-- Each conjugacy class of subgroups of `S_n` has at most `n!` members. -/
theorem subgroupCount_le_factorial_mul_subgroupConjClassCount (n : ℕ) :
    subgroupCount n ≤ n.factorial * subgroupConjClassCount n := by
  set G := Equiv.Perm (Fin n)
  set s := MulAction.orbitRel (ConjAct G) (Subgroup G)
  have hsurj : Function.Surjective
      (fun p : ConjAct G × Quotient s => p.1 • (p.2.out : Subgroup G)) := by
    intro H
    have h : s (Quotient.mk s H).out H := Quotient.mk_out (s := s) H
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp h
    refine ⟨(g⁻¹, Quotient.mk s H), ?_⟩
    change g⁻¹ • (Quotient.mk s H).out = H
    rw [← hg, inv_smul_smul]
  have hle := Nat.card_le_card_of_surjective _ hsurj
  rw [Nat.card_prod, Nat.card_congr (ConjAct.ofConjAct (G := G)).toEquiv, Nat.card_perm,
    Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at hle
  exact hle

/-- If T3 holds, then `log₂ (subgroupConjClassCount n) ≥ n²/16 - (1/8) n log₂ n - O(n)`. -/
theorem logb_subgroupConjClassCount_ge_of_T3 (hT3 : T3) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n : ℝ) ^ 2 / 16 - 1 / 8 * (n : ℝ) * Real.logb 2 n - C * n ≤
        Real.logb 2 (subgroupConjClassCount n) := by
  obtain ⟨C, hC, N, h⟩ := logb_subgroupCount_of_T3 hT3
  refine ⟨C, hC, N, fun n hn => ?_⟩
  have hs := (abs_le.mp (h n hn)).1
  have hc : (0 : ℝ) < subgroupConjClassCount n := by
    exact_mod_cast subgroupConjClassCount_pos n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hspos : (0 : ℝ) < subgroupCount n := by
    have h0 : 0 < subgroupCount n := Nat.card_pos
    exact_mod_cast h0
  have hle : (subgroupCount n : ℝ) ≤ n.factorial * subgroupConjClassCount n := by
    exact_mod_cast subgroupCount_le_factorial_mul_subgroupConjClassCount n
  have hlog : Real.logb 2 (subgroupCount n) ≤
      Real.logb 2 n.factorial + Real.logb 2 (subgroupConjClassCount n) := by
    rw [← Real.logb_mul hf.ne' hc.ne']
    exact Real.logb_le_logb_of_le (by norm_num) hspos hle
  have hfac : Real.logb 2 n.factorial ≤ n * Real.logb 2 n := by
    rw [← Real.logb_pow]
    apply Real.logb_le_logb_of_le (by norm_num) hf
    exact_mod_cast Nat.factorial_le_pow n
  linarith

end SymmetricSubgroupAsymptotics
