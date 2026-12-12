import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0012
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0012
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail12 = SuzFirstRow0012.literal ++ "\n" ++ tail13 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0012
