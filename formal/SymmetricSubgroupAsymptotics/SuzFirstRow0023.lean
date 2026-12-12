import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0023
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0011211212010022010200111222221002022011012201000211200100112100"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 23 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0023
