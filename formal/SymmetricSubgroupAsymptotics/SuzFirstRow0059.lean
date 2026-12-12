import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0059
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1101102000100212200201110212101020211210002021022002211102001020"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 59 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0059
