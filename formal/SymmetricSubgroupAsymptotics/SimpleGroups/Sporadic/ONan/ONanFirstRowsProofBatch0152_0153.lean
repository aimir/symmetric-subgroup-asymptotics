import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.ON
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.ONanFirstRow0152
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "00000000000000000000000000000000000000000000000000000000000000000000000000000000\n00000000000000000000000000010000000000000000000000000000000000000000000000"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 154 => nativeEntry CFSG.Models.MatrixGroups.ON.rows1 152 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.ONanFirstRow0152
namespace SymmetricSubgroupAsymptotics.ONanFirstRow0153
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "10012221200121002012101002112202200002210122221202210101211001010121111120011112\n02100212101210222001000202202122010201102122010122020100100111101111111001"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 154 => nativeEntry CFSG.Models.MatrixGroups.ON.rows1 153 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.ONanFirstRow0153
