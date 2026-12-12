import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0003
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1100222012100110200112100211000100212221122212201210100220122200"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 3 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0003
