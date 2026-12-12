import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzSecondRow0044
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0000000000000000000000000000000000000000000000000000000000100000"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows2 44 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzSecondRow0044
