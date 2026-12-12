import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0047
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0012221110111122022212122010211212111210021002110211011202110201"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 47 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0047
