import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.HN
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.HNFirstRow0000
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "10000000000000000000000000000000000000000000000000000000000000000000000000000000\n00000000000000000000000000000000000000000000000000000"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 133 => nativeEntry CFSG.Models.MatrixGroups.HN.rows1 0 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.HNFirstRow0000
