import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0010
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0010022210112210112211022102221210121021111220200222220102211102"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 10 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0010
