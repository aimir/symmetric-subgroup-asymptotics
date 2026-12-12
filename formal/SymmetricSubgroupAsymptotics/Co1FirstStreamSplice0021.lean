import SymmetricSubgroupAsymptotics.UpstreamCoOneMatrixSeeds
import SymmetricSubgroupAsymptotics.Co1FirstRow0021
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.Co1FirstStreamSplice0021
open UpstreamCoOneMatrixSeeds
def suffix : String := "110111111100000110100110\n010101110011101101011101\n010001000000110111111101\n"
def tail : String := "010101110011101101011101\n010001000000110111111101\n"
set_option maxRecDepth 65536 in
theorem step : suffix = Co1FirstRow0021.literal ++ "\n" ++ tail := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.Co1FirstStreamSplice0021
