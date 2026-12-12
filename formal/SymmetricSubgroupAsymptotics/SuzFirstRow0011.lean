import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0011
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1212201021110201002100011102022200111100002010210222010222211120"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 11 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0011
