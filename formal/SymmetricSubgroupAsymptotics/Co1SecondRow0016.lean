import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Co1
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.Co1SecondRow0016
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "101101100110011110000011"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 24 => nativeEntry CFSG.Models.MatrixGroups.Co1.rows2 16 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.Co1SecondRow0016
