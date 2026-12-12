import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0040
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0040
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail40 = SuzFirstRow0040.literal ++ "\n" ++ tail41 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0040
