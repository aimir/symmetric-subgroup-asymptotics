import SymmetricSubgroupAsymptotics.SuzFirstAllSpliceData
import SymmetricSubgroupAsymptotics.SuzFirstRow0002
import SymmetricSubgroupAsymptotics.SuzFirstSuffixSplice2
namespace SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0002
open SuzFirstAllSpliceData
set_option maxRecDepth 65536 in
theorem step : tail2 = SuzFirstRow0002.literal ++ "\n" ++ tail3 := by
  exact SuzFirstSuffixSplice2.step
end SymmetricSubgroupAsymptotics.SuzFirstAllSuffixSplice0002
