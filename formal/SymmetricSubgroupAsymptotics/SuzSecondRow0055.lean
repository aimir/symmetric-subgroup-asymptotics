import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzSecondRow0055
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0111021100100020000112000122122211121110102222010012120100100121"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows2 55 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzSecondRow0055
