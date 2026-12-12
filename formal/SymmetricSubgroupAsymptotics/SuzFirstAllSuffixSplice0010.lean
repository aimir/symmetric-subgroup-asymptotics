import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0010
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0010
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail10 = SuzFirstRow0010.literal ++ "\n" ++ tail11 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0010
