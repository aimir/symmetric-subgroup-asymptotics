import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0003
import SymmetricSubgroupAsymptotics.SuzFirstSuffixSplice3
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0003
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail3 = SuzFirstRow0003.literal ++ "\n" ++ tail4 := by
  exact SuzFirstSuffixSplice3.step
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0003
