import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzSecondRow0053
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0222100121110221022122010011211202211100102020221220111212102200"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows2 53 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzSecondRow0053
