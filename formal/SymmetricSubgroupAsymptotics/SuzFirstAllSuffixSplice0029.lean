import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0029
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0029
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail29 = SuzFirstRow0029.literal ++ "\n" ++ tail30 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0029
