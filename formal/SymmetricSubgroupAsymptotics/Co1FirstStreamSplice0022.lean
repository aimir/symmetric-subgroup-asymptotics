import SymmetricSubgroupAsymptotics.UpstreamCoOneMatrixSeeds
import SymmetricSubgroupAsymptotics.Co1FirstRow0022
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.Co1FirstStreamSplice0022
open UpstreamCoOneMatrixSeeds
def suffix : String := "010101110011101101011101\n010001000000110111111101\n"
def tail : String := "010001000000110111111101\n"
set_option maxRecDepth 65536 in
theorem step : suffix = Co1FirstRow0022.literal ++ "\n" ++ tail := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.Co1FirstStreamSplice0022
