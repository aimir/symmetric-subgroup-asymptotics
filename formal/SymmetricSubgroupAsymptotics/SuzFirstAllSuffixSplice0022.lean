import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0022
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0022
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail22 = SuzFirstRow0022.literal ++ "\n" ++ tail23 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0022
