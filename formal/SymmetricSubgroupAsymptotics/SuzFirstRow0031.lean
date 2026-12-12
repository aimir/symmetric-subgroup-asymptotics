import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0031
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0202211002002222211210002100202022021212001100222112201010201101"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 31 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0031
