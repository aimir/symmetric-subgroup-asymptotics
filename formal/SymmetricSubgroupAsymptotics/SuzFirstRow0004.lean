import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0004
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1120021120210102221002202000102112111120011222211000200202021002"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 4 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0004
