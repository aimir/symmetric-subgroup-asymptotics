import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0031
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0031
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail31 = SuzFirstRow0031.literal ++ "\n" ++ tail32 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0031
