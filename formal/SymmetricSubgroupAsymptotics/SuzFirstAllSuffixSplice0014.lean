import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0014
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0014
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail14 = SuzFirstRow0014.literal ++ "\n" ++ tail15 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0014
