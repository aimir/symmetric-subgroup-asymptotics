import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0051
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0102012211110020012121202100221021220202212112012201020101220202"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 51 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0051
