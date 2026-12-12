import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Co1
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.Co1SecondRow0006
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "001011001101011010011111"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 24 => nativeEntry CFSG.Models.MatrixGroups.Co1.rows2 6 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.Co1SecondRow0006
