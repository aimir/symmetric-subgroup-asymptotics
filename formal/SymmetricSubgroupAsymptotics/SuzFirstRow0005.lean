import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0005
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1010211112102120122202101210102112221000212121022212212220120200"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 5 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0005
