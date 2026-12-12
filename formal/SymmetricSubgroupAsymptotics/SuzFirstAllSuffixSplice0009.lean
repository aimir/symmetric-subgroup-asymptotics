import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0009
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0009
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail9 = SuzFirstRow0009.literal ++ "\n" ++ tail10 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0009
