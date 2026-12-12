import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0060
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0060
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail60 = SuzFirstRow0060.literal ++ "\n" ++ tail61 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0060
