import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Suz
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzFirstRow0035
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "0110202012112001212022110012222201100201001112022010020102110102"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 64 => nativeEntry CFSG.Models.MatrixGroups.Suz.rows1 35 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.SuzFirstRow0035
