import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0049
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0049
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail49 = SuzFirstRow0049.literal ++ "\n" ++ tail50 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0049
