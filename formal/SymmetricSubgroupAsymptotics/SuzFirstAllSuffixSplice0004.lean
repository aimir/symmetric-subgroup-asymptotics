import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0004
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0004
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail4 = SuzFirstRow0004.literal ++ "\n" ++ tail5 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0004
