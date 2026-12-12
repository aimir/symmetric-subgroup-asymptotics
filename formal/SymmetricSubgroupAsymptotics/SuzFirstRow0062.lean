import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0062
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0111122100202202221020020121221110112101200220210002011010220001"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 62 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0062
