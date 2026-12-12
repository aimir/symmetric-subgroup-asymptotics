import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0042
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0121121101120121211222201022210101210112110101112220201112202000"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 42 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0042
