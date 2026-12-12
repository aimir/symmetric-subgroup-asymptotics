import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0015
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0015
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail15 = SuzFirstRow0015.literal ++ "\n" ++ tail16 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0015
