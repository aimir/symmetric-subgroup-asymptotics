import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0025
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0100222201222100001122112202001202211000011212101001221210121211"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 25 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0025
