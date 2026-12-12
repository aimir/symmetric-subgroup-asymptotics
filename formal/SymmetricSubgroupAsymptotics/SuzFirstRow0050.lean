import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0050
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1010010211021112101200012220100000202122110021120012100211011102"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 50 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0050
