import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0055
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "2111101220001211001120022200220202100012111200211202210000121210"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 55 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0055
