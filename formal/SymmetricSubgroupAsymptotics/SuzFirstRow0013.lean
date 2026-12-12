import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0013
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1212211102221200002111112220000002210000012120111100122122211102"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 13 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0013
