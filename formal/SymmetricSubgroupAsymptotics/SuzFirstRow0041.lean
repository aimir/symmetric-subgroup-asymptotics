import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0041
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "1021222201220211010212001221021110112112021022222200000002001121"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 41 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0041
