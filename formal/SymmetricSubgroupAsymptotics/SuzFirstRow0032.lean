import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0032
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1012220210020102222210120122011220112110111020022021100010121110"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 32 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0032
