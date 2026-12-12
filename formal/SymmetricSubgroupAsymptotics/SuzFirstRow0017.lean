import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0017
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0100010001100212002212200120100220200110201021221122110102100100"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 17 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0017
