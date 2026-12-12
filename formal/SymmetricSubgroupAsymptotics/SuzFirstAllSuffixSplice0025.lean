import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0025
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0025
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail25 = SuzFirstRow0025.literal ++ "\n" ++ tail26 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0025
