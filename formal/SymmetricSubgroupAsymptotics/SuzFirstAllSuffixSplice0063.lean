import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0063
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0063
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail63 = SuzFirstRow0063.literal ++ "\n" ++ tail64 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0063
