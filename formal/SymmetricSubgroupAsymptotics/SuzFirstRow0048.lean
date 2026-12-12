import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0048
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0010000102220000101200102212200101022012101112002100112221012110"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 48 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0048
