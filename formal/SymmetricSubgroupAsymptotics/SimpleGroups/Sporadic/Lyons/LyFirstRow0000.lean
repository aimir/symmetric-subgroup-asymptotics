import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Ly
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.LyFirstRow0000
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "20000000000000000000000000000000000000000000000000000002000000000000000000000000\n0000000000000000000000000000000                                                 "
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 111 => nativeEntry CFSG.Models.MatrixGroups.Ly.rows1 0 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.LyFirstRow0000
