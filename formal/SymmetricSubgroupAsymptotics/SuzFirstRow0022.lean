import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0022
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0110210010220200010201221000000110122101100112000012121122002121"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 22 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0022
