import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0027
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0027
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail27 = SuzFirstRow0027.literal ++ "\n" ++ tail28 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0027
