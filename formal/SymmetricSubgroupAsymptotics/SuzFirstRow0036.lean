import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0036
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0110022022011021101122100211211100000021110111002202221212221102"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 36 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0036
