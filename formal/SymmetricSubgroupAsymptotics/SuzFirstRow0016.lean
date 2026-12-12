import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0016
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0000202021202110212000012011210211202112021202212112211011021202"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 16 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0016
