import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0008
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1221120012120120201022020001222101021021201202000021200122121021"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 8 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0008
