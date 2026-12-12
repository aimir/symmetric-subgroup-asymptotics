import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0027
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "2111102000011102102020201210111210010120221200111102112112001202"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 27 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0027
