import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0001
import SymmetricSubgroupAsymptotics.SuzFirstSuffixSplice1
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0001
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail1 = SuzFirstRow0001.literal ++ "\n" ++ tail2 := by
  exact SuzFirstSuffixSplice1.step
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0001
