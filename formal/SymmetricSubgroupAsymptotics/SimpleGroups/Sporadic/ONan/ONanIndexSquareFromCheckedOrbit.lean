import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONSchreierActualBasis
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONConcreteLowerBound
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONanCheckedRowSeedUnitsEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.LeastProperIndexPermutationBound
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONanNativeActionBound

/-! SOURCE ONLY: strict index-square field on the exact old ON carrier.
The independent outer-budget field remains unresolved; no callback is removed. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.ONanIndexSquareFromCheckedOrbit
open PrimitiveSocleRawStructure

-- Changed 2026-12-06 (Lean 4.35): the action and the order bound come from the module file
-- `ONanNativeActionBound` (here `rho.comp e.toMonoidHom` hit the maximum recursion depth).
theorem index_square
    [Finite CFSG.Models.MatrixGroups.ON.Model]
    [IsSimpleGroup CFSG.Models.MatrixGroups.ON.Model]
    (ell : ℕ) (hell : LeastProperIndex CFSG.Models.MatrixGroups.ON.Model ell) :
    ell ^ 2 < Nat.card CFSG.Models.MatrixGroups.ON.Model := by
  obtain ⟨⟨action, hinj⟩, hlower⟩ :=
    @ONanNativeActionBound.action_and_card CFSG.Models.MatrixGroups.ON.Model (Subgroup.toGroup _)
      ONanCheckedRowSeedUnitsEquivalence.nativeToOld.symm
  have hindex : ell ≤ 245520 :=
    LeastProperIndexPermutationBound.le_degree 245520 action hinj ell hell
  have hscalar : (245520 : ℕ)^2 < 460815505920 := by decide
  exact (Nat.pow_le_pow_left hindex 2).trans_lt (hscalar.trans_le hlower)

end SymmetricSubgroupAsymptotics.ONanIndexSquareFromCheckedOrbit
