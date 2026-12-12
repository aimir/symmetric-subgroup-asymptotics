import SymmetricSubgroupAsymptotics.UpstreamCoOneMatrixSeeds
import SymmetricSubgroupAsymptotics.Co1SecondRow0019
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0019
open UpstreamCoOneMatrixSeeds
def suffix : String := "101100101101010000111111\n010010101010000001000100\n011100100100001110010100\n100110101100010110101000\n101001000010101000100011\n"
def tail : String := "010010101010000001000100\n011100100100001110010100\n100110101100010110101000\n101001000010101000100011\n"
set_option maxRecDepth 65536 in
theorem step : suffix = Co1SecondRow0019.literal ++ "\n" ++ tail := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0019
