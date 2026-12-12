import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0048
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0048
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail48 = SuzFirstRow0048.literal ++ "\n" ++ tail49 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0048
