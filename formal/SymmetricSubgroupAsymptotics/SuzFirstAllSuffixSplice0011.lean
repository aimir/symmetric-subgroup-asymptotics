import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0011
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0011
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail11 = SuzFirstRow0011.literal ++ "\n" ++ tail12 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0011
