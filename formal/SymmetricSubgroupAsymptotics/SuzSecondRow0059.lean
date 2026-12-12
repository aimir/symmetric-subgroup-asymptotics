import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzSecondRow0059
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0221111002020211222200021120121222210120021100012220100121222000"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows2 59 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzSecondRow0059
