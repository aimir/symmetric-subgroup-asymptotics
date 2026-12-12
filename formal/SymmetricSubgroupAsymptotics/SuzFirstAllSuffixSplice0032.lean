import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0032
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0032
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail32 = SuzFirstRow0032.literal ++ "\n" ++ tail33 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0032
