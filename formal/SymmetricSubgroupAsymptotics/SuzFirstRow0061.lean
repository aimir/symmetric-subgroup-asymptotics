import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0061
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0101022012021210222000001002200101022121121110200100011210210000"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 61 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0061
