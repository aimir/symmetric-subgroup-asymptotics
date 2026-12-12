import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0008
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0008
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail8 = SuzFirstRow0008.literal ++ "\n" ++ tail9 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0008
