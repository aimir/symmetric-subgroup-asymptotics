import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0001
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1000012000202201002202111021202011102120201221012020220112112011"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 1 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0001
