import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0063
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1021102110010222111202101210002200221210211211210122112001120120"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 63 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0063
