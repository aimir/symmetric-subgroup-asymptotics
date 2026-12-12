import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0038
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0038
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail38 = SuzFirstRow0038.literal ++ "\n" ++ tail39 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0038
