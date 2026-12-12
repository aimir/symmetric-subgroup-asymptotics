import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Co1
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.Co1FirstRow0010
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "101001011001101001010110"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 24 => nativeEntry CFSG.Models.MatrixGroups.Co1.rows1 10 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.Co1FirstRow0010
