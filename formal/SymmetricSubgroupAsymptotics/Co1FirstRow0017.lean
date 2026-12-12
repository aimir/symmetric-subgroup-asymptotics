import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Co1
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.Co1FirstRow0017
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "100010011110100111101100"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 24 => nativeEntry CFSG.Models.MatrixGroups.Co1.rows1 17 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.Co1FirstRow0017
