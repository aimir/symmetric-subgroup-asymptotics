import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0056
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0056
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail56 = SuzFirstRow0056.literal ++ "\n" ++ tail57 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0056
