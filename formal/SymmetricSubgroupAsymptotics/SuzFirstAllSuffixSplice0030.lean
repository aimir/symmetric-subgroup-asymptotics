import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0030
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0030
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail30 = SuzFirstRow0030.literal ++ "\n" ++ tail31 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0030
