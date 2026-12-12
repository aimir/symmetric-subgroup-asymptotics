import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0016
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0016
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail16 = SuzFirstRow0016.literal ++ "\n" ++ tail17 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0016
