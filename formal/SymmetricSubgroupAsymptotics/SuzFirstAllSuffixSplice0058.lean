import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0058
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0058
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail58 = SuzFirstRow0058.literal ++ "\n" ++ tail59 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0058
