import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0020
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "2002120021101001220101012121022220200010200012200212100101012112"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 20 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0020
