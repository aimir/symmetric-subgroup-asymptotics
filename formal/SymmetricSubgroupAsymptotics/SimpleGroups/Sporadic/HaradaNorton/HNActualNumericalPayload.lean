import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.LargeSubgroupIndexSquare
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNLargeSubgroup
import SymmetricSubgroupAsymptotics.SimpleGroups.ActualSporadicNumericalTransport
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNCheckedRowSeedUnitsEquivalence
import CFSG.Sporadic.HNSchreier.FullAut

set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.HNActualNumericalPayload
open PrimitiveSocleRawStructure

attribute [local irreducible] CFSG.Blueprint.NativeSporadic.seedMonoid
  CFSG.Blueprint.NativeSporadic.decode CFSG.Blueprint.NativeSporadic.HNSeed1
  CFSG.Blueprint.NativeSporadic.HNSeed2
  HNCheckedRowSeedUnitsEquivalence.nativeToOld

theorem polymorphic_bounds {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (e : G ≃* CFSG.Blueprint.NativeSporadic.HN) (hn : ¬IsMulCommutative G)
    (ell : ℕ) (hell : LeastProperIndex G ell) :
    ell^2 < Nat.card G ∧ SufficientOuterOrderBudget ell (Nat.card (Outer G)) := by
  have hsquare : ell^2 < Nat.card G := by
    obtain ⟨K, hK, hlarge⟩ := HNLargeSubgroup.large_subgroup_of_equiv e
    exact LargeSubgroupIndexSquare.of_subgroup K hK hlarge ell hell
  -- Lean 4.35: with the groups left implicit, unifying the multiplication of the matrix units
  -- exceeds the recursion limit (as for Ly and O'N), so they are named.
  have houter : Nat.card (Outer G) ≤ 2 :=
    @ActualSporadicNumericalTransport.outer_card_le_two G CFSG.Blueprint.NativeSporadic.HN
      (inferInstance : Group G) (inferInstance : Group CFSG.Blueprint.NativeSporadic.HN) e
      CFSG.Sporadic.HNSchreier.card_outer_HN.le
  exact ⟨hsquare,
    ActualSporadicNumericalTransport.outer_budget_of_le_two hn houter ell hell⟩

theorem bounds [Finite CFSG.Models.MatrixGroups.HN.Model]
    [IsSimpleGroup CFSG.Models.MatrixGroups.HN.Model]
    (hn : ¬IsMulCommutative CFSG.Models.MatrixGroups.HN.Model)
    (ell : ℕ) (hell : LeastProperIndex CFSG.Models.MatrixGroups.HN.Model ell) :
    ell^2 < Nat.card CFSG.Models.MatrixGroups.HN.Model ∧
      SufficientOuterOrderBudget ell (Nat.card (Outer CFSG.Models.MatrixGroups.HN.Model)) :=
  @polymorphic_bounds CFSG.Models.MatrixGroups.HN.Model inferInstance inferInstance inferInstance
    HNCheckedRowSeedUnitsEquivalence.nativeToOld.symm hn ell hell
end SymmetricSubgroupAsymptotics.HNActualNumericalPayload
