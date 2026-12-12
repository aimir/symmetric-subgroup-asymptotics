import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0046
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1021001000011010221111221010200021012220011120000200012011010112"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 46 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0046
