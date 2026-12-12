import SymmetricSubgroupAsymptotics.UpstreamCoOneMatrixSeeds
import SymmetricSubgroupAsymptotics.Co1SecondRow0021
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0021
open UpstreamCoOneMatrixSeeds
def suffix : String := "011100100100001110010100\n100110101100010110101000\n101001000010101000100011\n"
def tail : String := "100110101100010110101000\n101001000010101000100011\n"
set_option maxRecDepth 65536 in
theorem step : suffix = Co1SecondRow0021.literal ++ "\n" ++ tail := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0021
