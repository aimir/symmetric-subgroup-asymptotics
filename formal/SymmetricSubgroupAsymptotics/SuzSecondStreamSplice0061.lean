import SymmetricSubgroupAsymptotics.UpstreamSuzMatrixSeeds
import SymmetricSubgroupAsymptotics.SuzSecondRow0061
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzSecondStreamSplice0061
open UpstreamSuzMatrixSeeds
def suffix : String := "0000000000000000000000000000000000100000000000000000000000000000\n1102021120212201112111200001010220212201000222122000001211102002\n1210122010202010101220011220210202022111120111121210200120020012\n"
def tail : String := "1102021120212201112111200001010220212201000222122000001211102002\n1210122010202010101220011220210202022111120111121210200120020012\n"
set_option maxRecDepth 65536 in
theorem step : suffix = SuzSecondRow0061.literal ++ "\n" ++ tail := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzSecondStreamSplice0061
