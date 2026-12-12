import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0009
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "2020220020002212121212212210221210011120000021222211201001110001"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 9 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0009
