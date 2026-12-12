import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzSecondRow0056
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1002212111112111201010001120212000022002100122210010100012100100"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows2 56 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzSecondRow0056
