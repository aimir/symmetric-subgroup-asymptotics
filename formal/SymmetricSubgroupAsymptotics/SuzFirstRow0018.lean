import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0018
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1100102200222001000012121202101022112102121010201201012012212211"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 18 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0018
