import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0005
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0005
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail5 = SuzFirstRow0005.literal ++ "\n" ++ tail6 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0005
