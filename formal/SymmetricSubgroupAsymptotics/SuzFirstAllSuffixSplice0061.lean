import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0061
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0061
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail61 = SuzFirstRow0061.literal ++ "\n" ++ tail62 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0061
