import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.JankoFourActualNativeEquivalenceLegacy
import SymmetricSubgroupAsymptotics.Analysis.NumericalOuterTwoTransport
import CFSG.Sporadic.Bridge.J4Surj
import CFSG.Sporadic.J4
import CFSG.Sporadic.J4.LocalOrder
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.JankoFourOuterNarrow

/-! A sixth sufficient numerical payload. The index witness is the literal
upstream subgroup Hj of the actual generated matrix group J, whose proved
cardinality is 501397585920. No advertised subgroup isomorphism is assumed. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.JankoFourUpstreamNumericalBounds
open PrimitiveSocleRawStructure

/-- The actual defining-presentation comparison followed by upstream's
complete native-to-TauCeti equivalence. -/
def oldEquivNative : CFSG.Models.Presentations.J4.Model ≃*
    CFSG.Blueprint.NativeSporadic.J4 := JankoFourActualNativeEquivalenceLegacy.equiv

def oldEquivMatrixGroup : CFSG.Models.Presentations.J4.Model ≃*
    CFSG.Sporadic.J4.J :=
  oldEquivNative.trans (CFSG.Sporadic.J4.seedEquiv CFSG.Sporadic.J4.j4Facts.mat)

theorem local_subgroup_proper : CFSG.Sporadic.J4.Hj ≠ ⊤ := by
  intro ht
  have hc := CFSG.Sporadic.J4.card_Hj CFSG.Sporadic.J4.j4Facts
  rw [ht, Subgroup.card_top, CFSG.Sporadic.J4.card_J CFSG.Sporadic.J4.j4Facts] at hc
  norm_num at hc

theorem local_subgroup_index : CFSG.Sporadic.J4.Hj.index = 173067389 := by
  rw [Subgroup.index_eq_card_div, CFSG.Sporadic.J4.card_J CFSG.Sporadic.J4.j4Facts,
    CFSG.Sporadic.J4.card_Hj CFSG.Sporadic.J4.j4Facts]
  -- In Lean 4.35 the `rw` closes the literal division by `rfl`; the former `decide` is gone.

theorem least_index_le (ell : ℕ)
    (hell : LeastProperIndex CFSG.Models.Presentations.J4.Model ell) :
    ell ≤ 173067389 := by
  have hm := @CFSGReduction.leastProperIndex_of_mulEquiv CFSG.Models.Presentations.J4.Model
    CFSG.Sporadic.J4.J inferInstance inferInstance oldEquivMatrixGroup ell hell
  exact (hm.2 CFSG.Sporadic.J4.Hj local_subgroup_proper).trans_eq local_subgroup_index

theorem index_square (ell : ℕ)
    (hell : LeastProperIndex CFSG.Models.Presentations.J4.Model ell) :
    ell ^ 2 < Nat.card CFSG.Models.Presentations.J4.Model := by
  have hc : (173067389 : ℕ) ^ 2 < Nat.card CFSG.Models.Presentations.J4.Model := by
    rw [Nat.card_congr oldEquivNative.toEquiv, CFSG.Sporadic.J4.card_J4]
    decide
  exact (Nat.pow_le_pow_left (least_index_le ell hell) 2).trans_lt hc

theorem outer_card_le_two : Nat.card (Outer CFSG.Models.Presentations.J4.Model) ≤ 2 :=
  @NumericalOuterTwoTransport.outer_card_le_of_actual_equiv CFSG.Models.Presentations.J4.Model
    CFSG.Blueprint.NativeSporadic.J4 inferInstance inferInstance oldEquivNative 2
    (UpstreamJankoFourNativeEquivalence.outer_card_eq_one.le.trans (by decide))

theorem numerical_bounds [Finite CFSG.Models.Presentations.J4.Model]
    [IsSimpleGroup CFSG.Models.Presentations.J4.Model]
    (hn : ¬IsMulCommutative CFSG.Models.Presentations.J4.Model)
    (ell : ℕ) (hell : LeastProperIndex CFSG.Models.Presentations.J4.Model ell) :
    ell ^ 2 < Nat.card CFSG.Models.Presentations.J4.Model ∧
      SufficientOuterOrderBudget ell (Nat.card (Outer CFSG.Models.Presentations.J4.Model)) :=
  ⟨index_square ell hell,
    NumericalOuterTwoTransport.sufficient_budget_of_le_two hn outer_card_le_two ell hell⟩

end SymmetricSubgroupAsymptotics.JankoFourUpstreamNumericalBounds
