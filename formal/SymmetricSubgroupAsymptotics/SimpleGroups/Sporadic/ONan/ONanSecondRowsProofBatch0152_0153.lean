import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.ON
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.ONanSecondRow0152
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "11201011011100212201112000002200102210002112011120112121200000110101211001112201\n00100022221110000001020111000110012022212120020212110002111110010001021221"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 154 => nativeEntry CFSG.Models.MatrixGroups.ON.rows2 152 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.ONanSecondRow0152
namespace SymmetricSubgroupAsymptotics.ONanSecondRow0153
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "00000000000000000000000000000000000000000000000000100000000000000000000000000000\n00000000000000000000000000000000000000000000000000000000000000000000000000"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 154 => nativeEntry CFSG.Models.MatrixGroups.ON.rows2 153 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.ONanSecondRow0153
