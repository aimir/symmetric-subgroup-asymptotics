import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0026
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1022011122112220210022021202120100212200212020022022200110101221"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 26 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0026
