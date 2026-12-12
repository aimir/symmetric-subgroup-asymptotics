import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0043
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0043
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail43 = SuzFirstRow0043.literal ++ "\n" ++ tail44 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0043
