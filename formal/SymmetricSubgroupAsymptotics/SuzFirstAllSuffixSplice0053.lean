import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0053
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0053
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail53 = SuzFirstRow0053.literal ++ "\n" ++ tail54 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0053
