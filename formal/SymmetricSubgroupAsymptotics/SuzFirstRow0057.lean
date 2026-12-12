import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0057
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0101012102010122202220020221222102122201222101101101121111120010"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 57 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0057
