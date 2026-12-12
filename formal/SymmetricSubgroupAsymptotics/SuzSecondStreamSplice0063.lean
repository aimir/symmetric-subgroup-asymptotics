import SymmetricSubgroupAsymptotics.UpstreamSuzMatrixSeeds
import SymmetricSubgroupAsymptotics.SuzSecondRow0063
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.SuzSecondStreamSplice0063
open UpstreamSuzMatrixSeeds
def suffix : String := "1210122010202010101220011220210202022111120111121210200120020012\n"
def tail : String := ""
set_option maxRecDepth 65536 in
theorem step : suffix = SuzSecondRow0063.literal ++ "\n" ++ tail := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append]
  rfl
end SymmetricSubgroupAsymptotics.SuzSecondStreamSplice0063
