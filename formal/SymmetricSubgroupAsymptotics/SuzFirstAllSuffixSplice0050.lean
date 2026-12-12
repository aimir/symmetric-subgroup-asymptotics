import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0050
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0050
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail50 = SuzFirstRow0050.literal ++ "\n" ++ tail51 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0050
