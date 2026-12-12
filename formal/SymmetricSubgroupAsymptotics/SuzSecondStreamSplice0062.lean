import SymmetricSubgroupAsymptotics.UpstreamSuzMatrixSeeds
import SymmetricSubgroupAsymptotics.SuzSecondRow0062
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzSecondStreamSplice0062
open UpstreamSuzMatrixSeeds
def suffix : String := "1102021120212201112111200001010220212201000222122000001211102002\n1210122010202010101220011220210202022111120111121210200120020012\n"
def tail : String := "1210122010202010101220011220210202022111120111121210200120020012\n"
set_option maxRecDepth 65536 in
theorem step : suffix = SuzSecondRow0062.literal ++ "\n" ++ tail := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzSecondStreamSplice0062
