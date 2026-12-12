import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0041
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0041
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail41 = SuzFirstRow0041.literal ++ "\n" ++ tail42 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0041
