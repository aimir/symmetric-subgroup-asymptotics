import SymmetricSubgroupAsymptotics.UpstreamCoThreeTauCetiEquivalence
import SymmetricSubgroupAsymptotics.CoThreeActualNativeMatrixEquivalence

/-! Exact actual classification target to the original old Co3 matrix
carrier. The genuine native/TauCeti theorem is composed with the semantic
seed/finite-monoid equivalence; there is no recognition or order premise. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CoThreeActualTauCetiOldModelEquivalence

def equiv : TauCeti.SporadicName.Co3.Group ≃* CFSG.Models.MatrixGroups.Co3.Model :=
  UpstreamCoThreeTauCetiEquivalence.equiv.symm.trans
    CoThreeActualNativeMatrixEquivalence.nativeToOld

end SymmetricSubgroupAsymptotics.CoThreeActualTauCetiOldModelEquivalence
