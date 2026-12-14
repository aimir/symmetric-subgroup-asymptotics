import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.Fi22OldNativeFromCentralFields
import SymmetricSubgroupAsymptotics.SimpleGroups.LMMProperSubgroupSquare
import SymmetricSubgroupAsymptotics.Analysis.NumericalAutQuotient
import SymmetricSubgroupAsymptotics.Analysis.NumericalOuterTwoTransport
import CFSG.Monster.B.Fischer.Fi22GraphAut
import CFSG.Monster.B.Fischer.Fi22GraphBound
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Fi22NumericalLargeSubgroup
open PrimitiveSocleRawStructure CFSG.Sporadic.Fi22 CFSG.Monster.B.Fischer
attribute [local irreducible] fi22EquivJ fi22PermEquiv
  Fi22OldNativeFromCentralFields.nativeToOld

theorem local_proper : lvl 1 ≠ ⊤ := by
  intro ht
  have hc := card_lvl_one
  rw [ht, Subgroup.card_top, card_J] at hc
  norm_num at hc

theorem local_large : Nat.card J < (Nat.card (lvl 1))^2 := by
  rw [card_J, card_lvl_one]
  decide

theorem aut_card_le : Nat.card (MulAut fi22P) ≤ 2 * Nat.card fi22P := by
  have h := (Nat.card_le_card_of_injective _ fi22Phi_injective).trans
    CTUC_Fi22_graph_automorphism_order_bound.1
  -- Lean 4.35: `rw` closes the goal itself (the `decide` that followed found no goal).
  exact h.trans_eq (by rw [card_fi22P])

/-- Non-commutativity transported along an isomorphism (`isMulCommutative_congr`, used here
before the Lean 4.35 port, is not available under that name). -/
private theorem not_isMulCommutative_of_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : ¬IsMulCommutative G) : ¬IsMulCommutative H := fun hc =>
  hG ⟨⟨fun a b => by
    have h := hc.is_comm.comm (e a) (e b)
    simpa using congrArg e.symm h⟩⟩

theorem bounds [Finite CFSG.Models.Fischer22] [IsSimpleGroup CFSG.Models.Fischer22]
    (hn : ¬IsMulCommutative CFSG.Models.Fischer22)
    (ell : ℕ) (hell : LeastProperIndex CFSG.Models.Fischer22 ell) :
    ell^2 < Nat.card CFSG.Models.Fischer22 ∧
      SufficientOuterOrderBudget ell (Nat.card (Outer CFSG.Models.Fischer22)) := by
  let e : CFSG.Models.Fischer22 ≃* J :=
    Fi22OldNativeFromCentralFields.nativeToOld.symm.trans fi22EquivJ
  let ep : CFSG.Models.Fischer22 ≃* fi22P :=
    Fi22OldNativeFromCentralFields.nativeToOld.symm.trans fi22PermEquiv
  letI : IsSimpleGroup fi22P := ep.symm.isSimpleGroup
  have hnon : ¬IsMulCommutative fi22P :=
    @not_isMulCommutative_of_equiv CFSG.Models.Fischer22 fi22P inferInstance inferInstance ep hn
  have hs := LMMProperSubgroupSquare.least_index_square
    (lvl 1) local_proper local_large ell
    (@CFSGReduction.leastProperIndex_of_mulEquiv CFSG.Models.Fischer22 J inferInstance
      inferInstance e ell hell)
  have hsq : ell^2 < Nat.card CFSG.Models.Fischer22 := by
    rw [Nat.card_congr e.toEquiv]
    exact hs
  have hout : Nat.card (Outer CFSG.Models.Fischer22) ≤ 2 := by
    rw [@CFSGReduction.outer_card_congr CFSG.Models.Fischer22 fi22P inferInstance inferInstance ep]
    exact NumericalAutQuotient.outer_card_le hnon aut_card_le
  exact ⟨hsq, NumericalOuterTwoTransport.sufficient_budget_of_le_two hn hout ell hell⟩
end SymmetricSubgroupAsymptotics.Fi22NumericalLargeSubgroup
