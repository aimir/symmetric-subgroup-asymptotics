import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0014
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1001202220101100200212010221122022000112100022021202202212112010"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 14 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0014
