import SymmetricSubgroupAsymptotics.UpstreamCoOneMatrixSeeds
import SymmetricSubgroupAsymptotics.Co1FirstRow0020
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.Co1FirstStreamSplice0020
open UpstreamCoOneMatrixSeeds
def suffix : String := "001101111000000100101001\n110111111100000110100110\n010101110011101101011101\n010001000000110111111101\n"
def tail : String := "110111111100000110100110\n010101110011101101011101\n010001000000110111111101\n"
set_option maxRecDepth 65536 in
theorem step : suffix = Co1FirstRow0020.literal ++ "\n" ++ tail := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.Co1FirstStreamSplice0020
