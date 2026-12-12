import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0029
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0002101222001211111000022012002021212112211201110101120021010001"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 29 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0029
