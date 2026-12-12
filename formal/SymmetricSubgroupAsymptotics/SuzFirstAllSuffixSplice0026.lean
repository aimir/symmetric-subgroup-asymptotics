import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0026
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0026
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail26 = SuzFirstRow0026.literal ++ "\n" ++ tail27 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0026
