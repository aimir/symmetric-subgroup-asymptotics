import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0039
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0039
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail39 = SuzFirstRow0039.literal ++ "\n" ++ tail40 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0039
