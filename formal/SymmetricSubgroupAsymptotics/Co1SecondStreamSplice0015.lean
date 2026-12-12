import SymmetricSubgroupAsymptotics.UpstreamCoOneMatrixSeeds
import SymmetricSubgroupAsymptotics.Co1SecondRow0015
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0015
open UpstreamCoOneMatrixSeeds
def suffix : String := "110111100001001101000010\n101101100110011110000011\n111100000110011101001010\n110100111010000010000111\n101100101101010000111111\n010010101010000001000100\n011100100100001110010100\n100110101100010110101000\n101001000010101000100011\n"
def tail : String := "101101100110011110000011\n111100000110011101001010\n110100111010000010000111\n101100101101010000111111\n010010101010000001000100\n011100100100001110010100\n100110101100010110101000\n101001000010101000100011\n"
set_option maxRecDepth 65536 in
theorem step : suffix = Co1SecondRow0015.literal ++ "\n" ++ tail := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0015
