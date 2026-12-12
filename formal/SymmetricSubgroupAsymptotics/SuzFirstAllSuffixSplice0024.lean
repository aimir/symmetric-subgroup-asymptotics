import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0024
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0024
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail24 = SuzFirstRow0024.literal ++ "\n" ++ tail25 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0024
