import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0007
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1121120200012220102202102112112220021002002122022010221011222211"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 7 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0007
