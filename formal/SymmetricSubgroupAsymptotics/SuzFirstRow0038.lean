import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0038
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0012121000120122022021121101002110211121210122021211021022102210"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 38 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0038
