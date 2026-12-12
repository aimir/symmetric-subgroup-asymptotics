import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0033
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "2111100121111210211022220121001112111000210101201121021101120021"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 33 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0033
