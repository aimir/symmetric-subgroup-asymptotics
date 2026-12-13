import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.JankoOneActualNativeEquivalenceLegacy
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoOnePerm266MinimumIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.ActualSporadicNumericalTransport
import CFSG.Sporadic.Schreier.J1Outer

set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.JankoOneNumerical266
open PrimitiveSocleRawStructure
attribute [local irreducible] JankoOneActualNativeEquivalenceLegacy.equiv
  CFSG.Blueprint.NativeSporadic.seedMonoid CFSG.Blueprint.NativeSporadic.decode
  CFSG.Blueprint.NativeSporadic.J1Seed1 CFSG.Blueprint.NativeSporadic.J1Seed2

theorem card_model : Nat.card CFSG.Models.Presentations.J1.Model = 175560 :=
  (Nat.card_congr JankoOneActualNativeEquivalenceLegacy.equiv.toEquiv).trans
    CFSG.Sporadic.J1.card_J1

theorem index_square (ell : ℕ)
    (hell : LeastProperIndex CFSG.Models.Presentations.J1.Model ell) :
    ell ^ 2 < Nat.card CFSG.Models.Presentations.J1.Model := by
  have hi := CFSGJankoOnePerm266MinimumIndex.least_index_le_twoSixtySix ell hell
  rw [card_model]
  exact (Nat.pow_le_pow_left hi 2).trans_lt (by decide : (266 : ℕ) ^ 2 < 175560)

theorem outer_card_le_two : Nat.card (Outer CFSG.Models.Presentations.J1.Model) ≤ 2 := by
  apply @ActualSporadicNumericalTransport.outer_card_le_two
    CFSG.Models.Presentations.J1.Model CFSG.Blueprint.NativeSporadic.J1 inferInstance inferInstance
    JankoOneActualNativeEquivalenceLegacy.equiv
  rw [CFSG.Sporadic.Schreier.at_j1_schreier.1]
  decide

theorem bounds [Finite CFSG.Models.Presentations.J1.Model]
    [IsSimpleGroup CFSG.Models.Presentations.J1.Model]
    (hn : ¬IsMulCommutative CFSG.Models.Presentations.J1.Model)
    (ell : ℕ) (hell : LeastProperIndex CFSG.Models.Presentations.J1.Model ell) :
    ell ^ 2 < Nat.card CFSG.Models.Presentations.J1.Model ∧
      SufficientOuterOrderBudget ell (Nat.card (Outer CFSG.Models.Presentations.J1.Model)) :=
  ⟨index_square ell hell,
    ActualSporadicNumericalTransport.outer_budget_of_le_two hn outer_card_le_two ell hell⟩

end SymmetricSubgroupAsymptotics.JankoOneNumerical266
