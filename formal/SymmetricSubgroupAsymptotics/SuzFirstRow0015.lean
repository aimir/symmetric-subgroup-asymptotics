import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0015
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1222221122011120000102021220101200022021022010221010101200112120"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 15 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0015
