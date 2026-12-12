import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0054
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0054
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail54 = SuzFirstRow0054.literal ++ "\n" ++ tail55 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0054
