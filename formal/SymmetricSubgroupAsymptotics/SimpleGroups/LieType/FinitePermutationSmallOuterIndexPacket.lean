module

public import SymmetricSubgroupAsymptotics.Assembly.CFSGSufficientSimpleIndexBounds
public import Mathlib.GroupTheory.Index

@[expose] public section

/-! A group-level numerical packet from a faithful finite permutation model.
The lower bound on proper indices is proved separately from faithfulness. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.FinitePermutationSmallOuterIndexPacket
open PrimitiveSocleRawStructure

theorem least_index_le_degree {G : Type} [Group G] [Finite G] [Nontrivial G]
    {d : ℕ} (rho : G →* Equiv.Perm (Fin d)) (hinj : Function.Injective rho)
    (ell : ℕ) (hell : LeastProperIndex G ell) : ell ≤ d := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hperm : rho g ≠ 1 := by
    intro h
    exact hg (hinj (h.trans rho.map_one.symm))
  obtain ⟨x, hx⟩ : ∃ x : Fin d, rho g x ≠ x := by
    by_contra! h
    exact hperm (Equiv.ext h)
  letI : MulAction G (Fin d) := MulAction.compHom (Fin d) rho
  let K : Subgroup G := MulAction.stabilizer G x
  have hK : K ≠ ⊤ := by
    intro ht
    have hm : g ∈ K := by rw [ht]; trivial
    exact hx hm
  have hi : K.index ≤ d := by
    simpa only [Nat.card_fin] using!
      (MulAction.index_stabilizer G x).trans_le (Set.ncard_le_card _)
  exact (hell.2 K hK).trans hi

theorem outer_budget_of_le_two {ell out : ℕ} (hell : 2 ≤ ell) (hout : out ≤ 2) :
    SufficientOuterOrderBudget ell out := by
  have hL : (1 : ℝ) ≤ Real.logb 2 (ell : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hell : (2 : ℝ) ≤ ell)
    simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using! h
  have houtR : (out : ℝ) ≤ 2 := by exact_mod_cast hout
  exact ⟨by linarith, fun _ => by linarith, fun _ => hout.trans (by decide)⟩

theorem sufficient_index {G : Type} [Group G] [Finite G] [Nontrivial G]
    {d : ℕ} (rho : G →* Equiv.Perm (Fin d)) (hinj : Function.Injective rho)
    (hsquare : d ^ 2 < Nat.card G) (houter : Nat.card (Outer G) ≤ 2)
    (ell : ℕ) (hell : LeastProperIndex G ell) :
    ell ^ 2 < Nat.card G ∧ SufficientOuterOrderBudget ell (Nat.card (Outer G)) := by
  have hupper := least_index_le_degree rho hinj ell hell
  obtain ⟨K, hK, hindex⟩ := hell.1
  have hlower : 2 ≤ ell := by
    have h := K.one_lt_index_of_ne_top hK
    omega
  exact ⟨(Nat.pow_le_pow_left hupper 2).trans_lt hsquare,
    outer_budget_of_le_two hlower houter⟩
end SymmetricSubgroupAsymptotics.FinitePermutationSmallOuterIndexPacket
