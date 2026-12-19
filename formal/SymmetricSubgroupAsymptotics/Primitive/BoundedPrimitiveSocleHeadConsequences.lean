import SymmetricSubgroupAsymptotics.Primitive.PrimitiveRelativeHeadOrderBudgets
import Mathlib.Tactic
import SymmetricSubgroupAsymptotics.GroupTheory.SemisimpleNormalChart
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The existing116-row actual simple-socle correspondence already supplies
the strict ternary-head consumer on its entire domain. No253-row match is
constructed or assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics

/-- A specified perfect normal subgroup contained in every nontrivial
normal subgroup leaves only the actual quotient's prime-order budget. -/
theorem primeRelativeHead_le_quotientFactorization_of_perfect_unique
    (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (E : Subgroup G) [E.Normal] [Group.IsPerfect E]
    (hcontains : ∀ N : Subgroup G,N.Normal → N≠⊥ → E≤N)
    (N : Subgroup G) [N.Normal] :
    Module.finrank (ZMod p) (primeRelativeCharacters p N)≤(Nat.card (G⧸E)).factorization p := by
  by_cases hn : N=⊥
  · subst N
    rw [primeRelativeHead_perfect p]
    exact Nat.zero_le _
  · rw [primeRelativeHead_chain_perfect_kernel p E N (hcontains N inferInstance hn)]
    exact primeRelativeHead_le_groupFactorization p (normalChainQuotient E N)

end SymmetricSubgroupAsymptotics
