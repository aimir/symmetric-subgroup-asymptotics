import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzSecondRow0052
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "2020012212200010001201111111020212221011021110222110120122020220"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows2 52 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzSecondRow0052
