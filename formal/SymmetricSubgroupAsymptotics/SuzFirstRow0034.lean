import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0034
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "2002001122022022212020021001011211122202211221201211012112110220"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 34 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0034
