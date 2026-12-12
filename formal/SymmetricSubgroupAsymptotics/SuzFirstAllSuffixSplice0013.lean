import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0013
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0013
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail13 = SuzFirstRow0013.literal ++ "\n" ++ tail14 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0013
