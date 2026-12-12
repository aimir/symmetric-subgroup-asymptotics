import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzSecondRow0062
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1102021120212201112111200001010220212201000222122000001211102002"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows2 62 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzSecondRow0062
