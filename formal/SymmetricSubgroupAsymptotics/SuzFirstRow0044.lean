import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0044
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "2220121000110120222110201121022222000122202221112222020101020011"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 44 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0044
