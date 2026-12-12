import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0062
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0062
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail62 = SuzFirstRow0062.literal ++ "\n" ++ tail63 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0062
