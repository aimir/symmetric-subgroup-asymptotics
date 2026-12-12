import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0044
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0044
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail44 = SuzFirstRow0044.literal ++ "\n" ++ tail45 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0044
