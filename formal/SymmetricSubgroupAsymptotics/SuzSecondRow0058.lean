import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzSecondRow0058
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "2201222112022102100201010212102010211020010210010110120212210200"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows2 58 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzSecondRow0058
