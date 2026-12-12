import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzSecondRow0054
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "2100112002121012100211121211012122012201222221220000000211102112"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows2 54 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzSecondRow0054
