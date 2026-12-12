import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0030
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "2221102100001211002202101111221221212120121020201200212222110200"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 30 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0030
