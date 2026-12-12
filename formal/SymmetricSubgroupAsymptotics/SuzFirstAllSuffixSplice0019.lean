import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0019
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0019
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail19 = SuzFirstRow0019.literal ++ "\n" ++ tail20 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0019
