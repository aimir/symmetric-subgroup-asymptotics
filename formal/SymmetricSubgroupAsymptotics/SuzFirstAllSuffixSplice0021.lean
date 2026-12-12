import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0021
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0021
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail21 = SuzFirstRow0021.literal ++ "\n" ++ tail22 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0021
