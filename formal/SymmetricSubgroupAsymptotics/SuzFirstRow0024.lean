import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0024
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "2220201001000201122210012002120110212102221102000112010012020221"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 24 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0024
