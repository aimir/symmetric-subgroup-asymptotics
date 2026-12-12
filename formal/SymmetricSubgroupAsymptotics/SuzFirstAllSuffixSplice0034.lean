import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0034
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0034
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail34 = SuzFirstRow0034.literal ++ "\n" ++ tail35 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0034
