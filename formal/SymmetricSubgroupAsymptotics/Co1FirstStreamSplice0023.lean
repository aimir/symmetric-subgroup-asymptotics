import SymmetricSubgroupAsymptotics.UpstreamCoOneMatrixSeeds
import SymmetricSubgroupAsymptotics.Co1FirstRow0023
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.Co1FirstStreamSplice0023
open UpstreamCoOneMatrixSeeds
def suffix : String := "010001000000110111111101\n"
def tail : String := ""
set_option maxRecDepth 65536 in
theorem step : suffix = Co1FirstRow0023.literal ++ "\n" ++ tail := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.Co1FirstStreamSplice0023
