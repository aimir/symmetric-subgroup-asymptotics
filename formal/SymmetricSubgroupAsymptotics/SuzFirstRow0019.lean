import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0019
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0021121100212121212022111221120100100220011020112000021111121021"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 19 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0019
