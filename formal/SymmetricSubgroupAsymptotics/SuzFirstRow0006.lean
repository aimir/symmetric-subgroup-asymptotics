import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0006
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0102110120112022122220122012100200000210122111121110012200101021"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 6 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0006
