import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzSecondRow0063
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1210122010202010101220011220210202022111120111121210200120020012"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows2 63 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzSecondRow0063
