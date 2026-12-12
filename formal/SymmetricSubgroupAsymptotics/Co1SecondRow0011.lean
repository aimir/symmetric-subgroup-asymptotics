import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Co1
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.Co1SecondRow0011
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "110110000101001111001000"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 24 => nativeEntry CFSG.Models.MatrixGroups.Co1.rows2 11 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.Co1SecondRow0011
