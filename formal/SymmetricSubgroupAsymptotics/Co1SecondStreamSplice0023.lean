import SymmetricSubgroupAsymptotics.UpstreamCoOneMatrixSeeds
import SymmetricSubgroupAsymptotics.Co1SecondRow0023
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0023
open UpstreamCoOneMatrixSeeds
def suffix : String := "101001000010101000100011\n"
def tail : String := ""
set_option maxRecDepth 65536 in
theorem step : suffix = Co1SecondRow0023.literal ++ "\n" ++ tail := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0023
