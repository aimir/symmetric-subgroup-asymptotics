import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0000
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "2002100220221121211021000121211020201101212022021002221221220222"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 0 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0000
