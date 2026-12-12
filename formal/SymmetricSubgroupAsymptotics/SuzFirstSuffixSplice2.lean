import SymmetricSubgroupAsymptotics.SuzFirstFourSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0002
namespace SymmetricSubgroupAsymptotics.SuzFirstSuffixSplice2
open SuzFirstFourSpliceData
set_option maxRecDepth 65536 in
theorem step : tail2 = SuzFirstRow0002.literal ++ "\n" ++ tail3 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstSuffixSplice2
