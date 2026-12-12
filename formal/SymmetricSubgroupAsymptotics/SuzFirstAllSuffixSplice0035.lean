import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0035
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0035
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail35 = SuzFirstRow0035.literal ++ "\n" ++ tail36 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0035
