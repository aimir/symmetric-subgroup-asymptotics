import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.CFSGNativeFiniteSporadicData
import CFSG.Sporadic.Bridge.J2
import CFSG.Sporadic.Bridge.RuSurj
import CFSG.Sporadic.Bridge.ThSurj

set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeFiniteSporadicCarrierEquivalences
open CFSGNativeFiniteSporadicData
/-- Actual native seed carriers versus the literal Tau Ceti classifier
carriers. No historical original-presentation equivalence is used. -/
def equiv (i : Index) : Model i ≃* (actualName i).Group := by
  cases i with
  | j2 => exact Classical.choice CFSG.Sporadic.Bridge.J2.nonempty_mulEquiv
  | ru => exact Classical.choice CFSG.Sporadic.Bridge.Ru.nonempty_mulEquiv
  | th => exact Classical.choice CFSG.Sporadic.Bridge.Th.nonempty_mulEquiv
end SymmetricSubgroupAsymptotics.NativeFiniteSporadicCarrierEquivalences
