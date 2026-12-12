import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0023
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0023
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail23 = SuzFirstRow0023.literal ++ "\n" ++ tail24 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0023
