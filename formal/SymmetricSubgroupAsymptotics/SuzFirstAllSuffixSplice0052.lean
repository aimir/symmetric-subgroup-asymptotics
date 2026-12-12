import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0052
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0052
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail52 = SuzFirstRow0052.literal ++ "\n" ++ tail53 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0052
