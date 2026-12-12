import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0046
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0046
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail46 = SuzFirstRow0046.literal ++ "\n" ++ tail47 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0046
