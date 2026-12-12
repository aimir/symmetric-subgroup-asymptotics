import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0012
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0101020122111121122100200012002211121012112120110102011221211001"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 12 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0012
