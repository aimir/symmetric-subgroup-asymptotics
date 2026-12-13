import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.FischerTwentyFourPrimeActualOldEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.LMMProperSubgroupSquare
import SymmetricSubgroupAsymptotics.Analysis.NumericalAutQuotient
import SymmetricSubgroupAsymptotics.Analysis.NumericalOuterTwoTransport
import CFSG.Sporadic.FischerOddCore.FischerOuterFi24
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Fi24NumericalLargeSubgroup
open PrimitiveSocleRawStructure CFSG.Sporadic.Fi24
attribute [local irreducible] fi24EquivJ
  FischerTwentyFourPrimeActualOldEquivalence.nativeToOld

theorem local_proper : lvl 1 ≠ ⊤ := by
  intro ht
  have hc := card_lvl_one
  rw [ht, Subgroup.card_top, card_J] at hc
  norm_num at hc

theorem local_large : Nat.card J < (Nat.card (lvl 1))^2 := by
  rw [card_J, card_lvl_one]
  decide

theorem aut_card_le : Nat.card (MulAut J) ≤ 2 * Nat.card J := by
  have he : R ≃* MulAut J := MulEquiv.ofBijective conjJ
    ⟨conjJ_injective, CFSG.Sporadic.FischerOddCore.conjJ_surjective⟩
  rw [← Nat.card_congr he.toEquiv, card_R, card_J]

/-- Non-commutativity transported along an isomorphism (`isMulCommutative_congr`, used here
before the Lean 4.35 port, is not available under that name). -/
private theorem not_isMulCommutative_of_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : ¬IsMulCommutative G) : ¬IsMulCommutative H := fun hc =>
  hG ⟨⟨fun a b => by
    have h := hc.is_comm.comm (e a) (e b)
    simpa using congrArg e.symm h⟩⟩

/-- Simplicity transported along an isomorphism, for variable groups: on the matrix group `J` the
method `MulEquiv.isSimpleGroup` exceeds the recursion limit of Lean 4.35. -/
private theorem isSimpleGroup_of_equiv {G H : Type*} [Group G] [Group H] [IsSimpleGroup G]
    (e : G ≃* H) : IsSimpleGroup H := e.symm.isSimpleGroup

theorem bounds [Finite CFSG.Models.Fischer24Prime]
    [IsSimpleGroup CFSG.Models.Fischer24Prime]
    (hn : ¬IsMulCommutative CFSG.Models.Fischer24Prime)
    (ell : ℕ) (hell : LeastProperIndex CFSG.Models.Fischer24Prime ell) :
    ell^2 < Nat.card CFSG.Models.Fischer24Prime ∧
      SufficientOuterOrderBudget ell (Nat.card (Outer CFSG.Models.Fischer24Prime)) := by
  let e : CFSG.Models.Fischer24Prime ≃* J :=
    FischerTwentyFourPrimeActualOldEquivalence.nativeToOld.symm.trans fi24EquivJ
  have : IsSimpleGroup J :=
    @isSimpleGroup_of_equiv CFSG.Models.Fischer24Prime J inferInstance inferInstance inferInstance e
  have hnon : ¬IsMulCommutative J :=
    @not_isMulCommutative_of_equiv CFSG.Models.Fischer24Prime J inferInstance inferInstance e hn
  have hs := LMMProperSubgroupSquare.least_index_square
    (lvl 1) local_proper local_large ell
    (@CFSGReduction.leastProperIndex_of_mulEquiv CFSG.Models.Fischer24Prime J inferInstance
      inferInstance e ell hell)
  have hsq : ell^2 < Nat.card CFSG.Models.Fischer24Prime := by
    rw [Nat.card_congr e.toEquiv]
    exact hs
  have hout : Nat.card (Outer CFSG.Models.Fischer24Prime) ≤ 2 := by
    rw [@CFSGReduction.outer_card_congr CFSG.Models.Fischer24Prime J inferInstance inferInstance e]
    exact @NumericalAutQuotient.outer_card_le J inferInstance inferInstance inferInstance hnon 2
      aut_card_le
  exact ⟨hsq, NumericalOuterTwoTransport.sufficient_budget_of_le_two hn hout ell hell⟩
end SymmetricSubgroupAsymptotics.Fi24NumericalLargeSubgroup
