import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0060
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0212220201221120012010020211202102010121110111120100002002002121"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 60 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0060
