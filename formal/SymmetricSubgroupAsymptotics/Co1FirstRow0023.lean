import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Co1
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.Co1FirstRow0023
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "010001000000110111111101"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 24 => nativeEntry CFSG.Models.MatrixGroups.Co1.rows1 23 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.Co1FirstRow0023
