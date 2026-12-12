import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0054
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1011012112221121210021222000200100211222111000102111020020122122"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 54 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0054
