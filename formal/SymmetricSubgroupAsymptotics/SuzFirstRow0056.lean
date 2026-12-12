import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0056
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1210010010121011212200001211222010111111100120101102121110111102"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 56 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0056
