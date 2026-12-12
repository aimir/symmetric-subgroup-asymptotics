import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0017
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0017
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail17 = SuzFirstRow0017.literal ++ "\n" ++ tail18 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0017
