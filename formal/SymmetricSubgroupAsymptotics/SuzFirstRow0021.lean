import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0021
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1011121122100222002000020102000210221200202002000120102122112211"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 21 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0021
