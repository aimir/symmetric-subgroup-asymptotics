import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0036
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0036
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail36 = SuzFirstRow0036.literal ++ "\n" ++ tail37 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0036
