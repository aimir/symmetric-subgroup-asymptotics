import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0002
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "2020100101002202202201000101210202011121010202001222112110220011"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 2 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0002
