import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0051
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0051
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail51 = SuzFirstRow0051.literal ++ "\n" ++ tail52 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0051
