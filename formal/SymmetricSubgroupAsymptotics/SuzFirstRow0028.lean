import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0028
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0210221022221020211002000000022200001001021201010121112121212211"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 28 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0028
