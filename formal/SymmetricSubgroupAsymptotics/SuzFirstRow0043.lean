import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0043
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0002220210012202021112221122022022112202121111102010220211111010"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 43 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0043
