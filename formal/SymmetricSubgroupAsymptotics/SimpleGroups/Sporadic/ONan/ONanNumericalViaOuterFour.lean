import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONanIndexSquareFromCheckedOrbit
import SymmetricSubgroupAsymptotics.Analysis.NumericalOuterBoundSix
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONanCheckedRowSeedUnitsEquivalence
import CFSG.Sporadic.ONOddCore.OuterOrder
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.ONanNumericalViaOuterFour
open PrimitiveSocleRawStructure

theorem outer_card_le_four : Nat.card (Outer CFSG.Models.MatrixGroups.ON.Model) ≤ 4 :=
  @NumericalOuterTwoTransport.outer_card_le_of_actual_equiv CFSG.Models.MatrixGroups.ON.Model
    CFSG.Blueprint.NativeSporadic.ON inferInstance inferInstance
    ONanCheckedRowSeedUnitsEquivalence.nativeToOld.symm 4
    (Nat.le_of_dvd (by decide)
      CFSG.Sporadic.ONOddCore.r3e_on_outer_order_divides_four.1)

theorem numerical_bounds [Finite CFSG.Models.MatrixGroups.ON.Model]
    [IsSimpleGroup CFSG.Models.MatrixGroups.ON.Model]
    (hn : ¬IsMulCommutative CFSG.Models.MatrixGroups.ON.Model)
    (ell : ℕ) (hell : LeastProperIndex CFSG.Models.MatrixGroups.ON.Model ell) :
    ell^2 < Nat.card CFSG.Models.MatrixGroups.ON.Model ∧
      SufficientOuterOrderBudget ell (Nat.card (Outer CFSG.Models.MatrixGroups.ON.Model)) :=
  ⟨ONanIndexSquareFromCheckedOrbit.index_square ell hell,
    -- Lean 4.35: the group and its instances are named (recursion limit otherwise).
    @NumericalOuterBoundSix.sufficient_budget CFSG.Models.MatrixGroups.ON.Model inferInstance
      inferInstance inferInstance hn (outer_card_le_four.trans (by decide)) ell hell⟩

end SymmetricSubgroupAsymptotics.ONanNumericalViaOuterFour
