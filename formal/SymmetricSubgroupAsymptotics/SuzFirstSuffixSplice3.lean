import SymmetricSubgroupAsymptotics.SuzFirstFourSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0003
namespace SymmetricSubgroupAsymptotics.SuzFirstSuffixSplice3
open SuzFirstFourSpliceData
set_option maxRecDepth 65536 in
theorem step : tail3 = SuzFirstRow0003.literal ++ "\n" ++ tail4 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstSuffixSplice3
