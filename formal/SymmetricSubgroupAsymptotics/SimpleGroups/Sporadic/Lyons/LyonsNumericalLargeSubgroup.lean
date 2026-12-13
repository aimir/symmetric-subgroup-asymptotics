import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyonsLargeSubgroupNumericalData
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyCheckedRowSeedUnitsEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.ActualSporadicNumericalTransport

set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.LyonsNumericalLargeSubgroup
open PrimitiveSocleRawStructure
attribute [local irreducible] LyCheckedRowSeedUnitsEquivalence.nativeToOld
  CFSG.Blueprint.NativeSporadic.seedMonoid CFSG.Blueprint.NativeSporadic.decode
  CFSG.Blueprint.NativeSporadic.LySeed1 CFSG.Blueprint.NativeSporadic.LySeed2

def Model := CFSG.Models.MatrixGroups.Ly.Model
private def modelGroup : Group Model := by unfold Model; infer_instance
attribute [local instance] modelGroup
private def actualEquiv : Model ≃* CFSG.Blueprint.NativeSporadic.Ly :=
  LyCheckedRowSeedUnitsEquivalence.nativeToOld.symm
attribute [local irreducible] Model actualEquiv

private theorem index_square_transport {A B : Type} [Group A] [Group B]
    (e : A ≃* B)
    (hB : ∀ ell, LeastProperIndex B ell → ell^2 < Nat.card B)
    (ell : ℕ) (hA : LeastProperIndex A ell) : ell^2 < Nat.card A := by
  have h := hB ell (CFSGReduction.leastProperIndex_of_mulEquiv e ell hA)
  rw [Nat.card_congr e.toEquiv]
  exact h

theorem polymorphic_bounds {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (e : G ≃* CFSG.Blueprint.NativeSporadic.Ly) (hn : ¬IsMulCommutative G)
    (ell : ℕ) (hell : LeastProperIndex G ell) :
    ell^2 < Nat.card G ∧ SufficientOuterOrderBudget ell (Nat.card (Outer G)) := by
  have hcard : ell^2 < Nat.card G :=
    @index_square_transport G CFSG.Blueprint.NativeSporadic.Ly
      (inferInstance : Group G) (inferInstance : Group CFSG.Blueprint.NativeSporadic.Ly)
      e LyonsLargeSubgroupNumericalData.index_square ell hell
  have ho := ActualSporadicNumericalTransport.outer_card_le_two
    (G := G) (H := CFSG.Blueprint.NativeSporadic.Ly) e
    LyonsLargeSubgroupNumericalData.outer_card_le_two
  exact ⟨hcard, ActualSporadicNumericalTransport.outer_budget_of_le_two hn ho ell hell⟩

theorem bounds [Finite Model] [IsSimpleGroup Model]
    (hn : ¬IsMulCommutative Model) (ell : ℕ) (hell : LeastProperIndex Model ell) :
    ell^2 < Nat.card Model ∧ SufficientOuterOrderBudget ell (Nat.card (Outer Model)) :=
  polymorphic_bounds actualEquiv hn ell hell

end SymmetricSubgroupAsymptotics.LyonsNumericalLargeSubgroup
