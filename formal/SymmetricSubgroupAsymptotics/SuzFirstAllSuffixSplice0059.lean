import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0059
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0059
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail59 = SuzFirstRow0059.literal ++ "\n" ++ tail60 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0059
