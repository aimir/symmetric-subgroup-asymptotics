import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0037
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0037
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail37 = SuzFirstRow0037.literal ++ "\n" ++ tail38 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0037
