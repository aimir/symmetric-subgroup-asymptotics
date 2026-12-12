import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0057
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0057
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail57 = SuzFirstRow0057.literal ++ "\n" ++ tail58 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0057
