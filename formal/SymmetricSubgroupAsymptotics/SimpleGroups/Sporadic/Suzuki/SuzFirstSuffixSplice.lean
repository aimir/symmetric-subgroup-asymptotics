import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Suzuki.SuzFirstFourSpliceData
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Suzuki.SuzFirstRow
section

namespace SymmetricSubgroupAsymptotics.SuzFirstSuffixSplice1
open SuzFirstFourSpliceData
set_option maxRecDepth 65536 in
theorem step : tail1 = SuzFirstRow0001.literal ++ "\n" ++ tail2 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstSuffixSplice1

end

section

namespace SymmetricSubgroupAsymptotics.SuzFirstSuffixSplice2
open SuzFirstFourSpliceData
set_option maxRecDepth 65536 in
theorem step : tail2 = SuzFirstRow0002.literal ++ "\n" ++ tail3 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstSuffixSplice2

end

section

namespace SymmetricSubgroupAsymptotics.SuzFirstSuffixSplice3
open SuzFirstFourSpliceData
set_option maxRecDepth 65536 in
theorem step : tail3 = SuzFirstRow0003.literal ++ "\n" ++ tail4 := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzFirstSuffixSplice3

end
