import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0053
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0212212222010022100100211021211211001101111121210101121200211212"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 53 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0053
