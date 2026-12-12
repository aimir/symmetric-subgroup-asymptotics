import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzSecondRow0051
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "2011212200210111001012210001220211221120202011211112022120201101"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows2 51 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzSecondRow0051
