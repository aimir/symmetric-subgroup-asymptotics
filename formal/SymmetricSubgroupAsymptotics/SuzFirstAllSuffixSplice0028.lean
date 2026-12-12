import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0028
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0028
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail28 = SuzFirstRow0028.literal ++ "\n" ++ tail29 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0028
