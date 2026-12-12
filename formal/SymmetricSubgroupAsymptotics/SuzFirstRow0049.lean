import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0049
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1100222011111222111201221022201102010212020111012222102120100020"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 49 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0049
