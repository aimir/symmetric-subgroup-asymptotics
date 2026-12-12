import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzSecondRow0060
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "2021111202222221112101200111001102212002210120001221000211222202"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows2 60 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzSecondRow0060
