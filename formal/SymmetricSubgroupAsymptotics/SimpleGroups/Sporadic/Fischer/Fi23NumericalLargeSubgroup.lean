import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.Fi23OldNativeFromActual
import SymmetricSubgroupAsymptotics.SimpleGroups.LMMProperSubgroupSquare
import SymmetricSubgroupAsymptotics.SimpleGroups.ActualSporadicNumericalTransport
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGSimpleIndexTransport
import CFSG.Sporadic.FischerOddCore.Fi23Aut

/-! The least-index bound for Fi23 from a proper subgroup `lvl 1` of AxiomMath's Fi23 with
`|Fi23| < |lvl 1|²`, and the outer bound from `|Out Fi23| = 1`. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Fi23NumericalLargeSubgroup
open PrimitiveSocleRawStructure CFSG.Sporadic.Fi23
attribute [local irreducible] fi23EquivJ Fi23OldNativeFromActual.nativeToOld

theorem local_proper : lvl 1 ≠ ⊤ := by
  intro ht
  have hc := card_lvl_one
  rw [ht, Subgroup.card_top, card_J] at hc
  norm_num at hc

theorem local_large : Nat.card J < (Nat.card (lvl 1))^2 := by
  rw [card_J, card_lvl_one]
  decide

theorem bounds [Finite CFSG.Models.Fischer23] [IsSimpleGroup CFSG.Models.Fischer23]
    (hn : ¬IsMulCommutative CFSG.Models.Fischer23)
    (ell : ℕ) (hell : LeastProperIndex CFSG.Models.Fischer23 ell) :
    ell^2 < Nat.card CFSG.Models.Fischer23 ∧
      SufficientOuterOrderBudget ell (Nat.card (Outer CFSG.Models.Fischer23)) := by
  let e : CFSG.Models.Fischer23 ≃* J :=
    Fi23OldNativeFromActual.nativeToOld.symm.trans fi23EquivJ
  have hs := LMMProperSubgroupSquare.least_index_square
    (lvl 1) local_proper local_large ell
    (@CFSGReduction.leastProperIndex_of_mulEquiv CFSG.Models.Fischer23 J inferInstance
      inferInstance e ell hell)
  have hsq : ell^2 < Nat.card CFSG.Models.Fischer23 := by
    rw [Nat.card_congr e.toEquiv]
    exact hs
  have hout : Nat.card (Outer CFSG.Models.Fischer23) ≤ 2 :=
    @ActualSporadicNumericalTransport.outer_card_le_two CFSG.Models.Fischer23
      CFSG.Blueprint.NativeSporadic.Fi23 inferInstance inferInstance
      Fi23OldNativeFromActual.nativeToOld.symm
      (CFSG.Sporadic.FischerOddCore.card_outer_fi23.le.trans (by decide))
  exact ⟨hsq, ActualSporadicNumericalTransport.outer_budget_of_le_two hn hout ell hell⟩

end SymmetricSubgroupAsymptotics.Fi23NumericalLargeSubgroup
