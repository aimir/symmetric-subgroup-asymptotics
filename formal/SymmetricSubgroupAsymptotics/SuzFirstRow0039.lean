import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0039
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "2110001100110022111110102001200220210200120122111121210110201100"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 39 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0039
