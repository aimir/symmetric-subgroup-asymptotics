import SymmetricSubgroupAsymptotics.SuzFirstFourSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0001
namespace SymmetricSubgroupAsymptotics.SuzFirstSuffixSplice1
open SuzFirstFourSpliceData
set_option maxRecDepth 65536 in
theorem step : tail1 = SuzFirstRow0001.literal ++ "\n" ++ tail2 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstSuffixSplice1
