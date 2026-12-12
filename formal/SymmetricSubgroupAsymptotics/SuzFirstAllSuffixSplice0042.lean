import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0042
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0042
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail42 = SuzFirstRow0042.literal ++ "\n" ++ tail43 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0042
