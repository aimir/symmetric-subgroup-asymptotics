import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0033
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0033
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail33 = SuzFirstRow0033.literal ++ "\n" ++ tail34 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0033
