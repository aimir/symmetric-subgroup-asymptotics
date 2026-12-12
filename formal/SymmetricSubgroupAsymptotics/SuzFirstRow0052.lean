import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0052
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1210020201011110220210201022202111010112220222122122002220211202"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 52 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0052
