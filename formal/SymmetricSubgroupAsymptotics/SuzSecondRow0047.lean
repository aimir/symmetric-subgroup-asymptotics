import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzSecondRow0047
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0002212121121002010010220001002200221000202000220000000000000200"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows2 47 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzSecondRow0047
