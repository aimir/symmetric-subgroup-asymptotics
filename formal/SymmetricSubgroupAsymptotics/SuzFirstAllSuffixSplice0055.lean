import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0055
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0055
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail55 = SuzFirstRow0055.literal ++ "\n" ++ tail56 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0055
