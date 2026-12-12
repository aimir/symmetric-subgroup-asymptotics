import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0058
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "2021210111100111211111121022021001211010110020020120002122221210"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 58 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0058
