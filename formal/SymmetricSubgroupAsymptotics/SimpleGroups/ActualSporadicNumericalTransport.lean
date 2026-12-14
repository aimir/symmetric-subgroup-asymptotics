import SymmetricSubgroupAsymptotics.SimpleGroups.LeastProperIndexPermutationBound
import SymmetricSubgroupAsymptotics.Assembly.CFSGSufficientSimpleIndexBudgetCore
import CFSG.GroupTheory.NonabelianSimpleOrderSixty
import Mathlib.Data.Finite.Perm
import CFSG.Sporadic.Schreier.PairOuter

/-! Legacy-side transport of genuine action and outer bounds. Concrete
successors discharge every fact from actual upstream theorems. The actual
PairOuter equivalence avoids importing the old global classification menu.
The minimal budget core avoids GrowingComparatorPadding; proper index5 uses
the genuine generic nonabelian-simple order lower60, not LinearThreeSolvable. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.ActualSporadicNumericalTransport
open PrimitiveSocleRawStructure

/-- A faithful proper coset action of index at most4 would embed the
source into a group of order at most24, contradicting the actual generic
order-at-least60 theorem for a nonabelian finite simple group. -/
private theorem proper_index_five_le {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hn : ¬IsMulCommutative G) (K : Subgroup G) (hK : K ≠ ⊤) : 5 ≤ K.index := by
  classical
  by_contra hindex
  have hsmall : K.index ≤ 4 := by omega
  have hcore : K.normalCore = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K.normalCore with h | h
    · exact h
    · exact (hK (top_le_iff.mp (h ▸ K.normalCore_le))).elim
  let f : G →* Equiv.Perm (G ⧸ K) := MulAction.toPermHom G (G ⧸ K)
  have hf : Function.Injective f := by
    apply f.ker_eq_bot_iff.mp
    exact (Subgroup.normalCore_eq_ker K).symm.trans hcore
  have hperm : Nat.card (Equiv.Perm (G ⧸ K)) = K.index.factorial := by
    rw [Nat.card_perm, ← K.index_eq_card]
  have hcard : Nat.card G ≤ 24 := by
    have hh := Nat.card_le_card_of_injective f hf
    rw [hperm] at hh
    have hfact := Nat.factorial_le hsmall
    norm_num at hfact
    exact hh.trans hfact
  have hna : ∃ x y : G, x * y ≠ y * x := by
    by_contra! hc
    exact hn (isMulCommutative_iff.mpr hc)
  have h60 := CFSG.GroupTheory.nonabelian_simple_order_at_least_sixty inferInstance hna
  omega


def outerConventionEquiv (G : Type) [Group G] :
    Outer G ≃* CFSG.ComponentClassification.OuterAutomorphisms.Outer G :=
  QuotientGroup.quotientMulEquivOfEq
    (show PrimitiveSocleRawStructure.Inner G = CFSG.ComponentClassification.OuterAutomorphisms.inner G from rfl)

theorem outer_card_le_two {G H : Type} [Group G] [Group H] (e : G ≃* H)
    (h : Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer H) ≤ 2) :
    Nat.card (Outer G) ≤ 2 := by
  rw [Nat.card_congr (outerConventionEquiv G).toEquiv]
  exact CFSG.Sporadic.Schreier.outer_card_le_of_equiv h e

theorem outer_budget_of_le_two {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hn : ¬IsMulCommutative G) (h : Nat.card (Outer G) ≤ 2)
    (ell : ℕ) (hell : LeastProperIndex G ell) :
    SufficientOuterOrderBudget ell (Nat.card (Outer G)) := by
  have h5 : 5 ≤ ell := by
    obtain ⟨K, hK, he⟩ := hell.1
    simpa only [he] using proper_index_five_le hn K hK
  have hlog : (1 : ℝ) ≤ Real.logb 2 (ell : ℝ) := by
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ)<2)
      (by norm_num : (0 : ℝ)<2)
      (show (2 : ℝ) ≤ (ell : ℝ) by exact_mod_cast (show 2 ≤ ell by omega))
    simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ)<2)] using hh
  apply SufficientOuterOrderBudget.of_sharp h5
  have hout : (Nat.card (Outer G) : ℝ) ≤ 2 := by exact_mod_cast h
  linarith

theorem bounds_of_actual_equiv {G H : Type} [Group G] [Group H] [Finite G] [IsSimpleGroup G]
    (e : G ≃* H) (d : ℕ) (rho : H →* Equiv.Perm (Fin d))
    (hinj : Function.Injective rho) (hsize : d^2 < Nat.card H)
    (houter : Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer H) ≤ 2)
    (hn : ¬IsMulCommutative G) (ell : ℕ) (hell : LeastProperIndex G ell) :
    ell^2 < Nat.card G ∧ SufficientOuterOrderBudget ell (Nat.card (Outer G)) := by
  have hle : ell ≤ d := LeastProperIndexPermutationBound.le_degree d
    (rho.comp e.toMonoidHom) (hinj.comp e.injective) ell hell
  have horder : d^2 < Nat.card G := by
    simpa only [Nat.card_congr e.toEquiv] using hsize
  exact ⟨(Nat.pow_le_pow_left hle 2).trans_lt horder,
    outer_budget_of_le_two hn (outer_card_le_two e houter) ell hell⟩

end SymmetricSubgroupAsymptotics.ActualSporadicNumericalTransport
