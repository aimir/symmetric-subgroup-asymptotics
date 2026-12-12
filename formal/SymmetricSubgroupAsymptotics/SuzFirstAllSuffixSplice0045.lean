import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0045
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0045
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail45 = SuzFirstRow0045.literal ++ "\n" ++ tail46 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0045
