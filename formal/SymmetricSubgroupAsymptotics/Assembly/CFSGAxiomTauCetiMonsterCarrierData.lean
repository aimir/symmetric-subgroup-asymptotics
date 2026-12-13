import CFSG.Sporadic.Bridge.Y443Relabel
import CFSG.Sporadic.Bridge.Y322Central
import SymmetricSubgroupAsymptotics.Assembly.CFSGAxiomMonsterY443ElevenGenerators

/-! Literal Monster carrier map only. The chain is the defining carrier map
from the quantitative adapter, inlined here to avoid OuterM and odd-order imports.
No recognition, classification, cardinality or quantitative hypothesis is added. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomTauCetiMonsterCarrier
open CFSGAxiomMonsterY443ElevenGenerators

def rawMulEquiv : MonsterY443Derived ≃* TauCeti.SporadicName.M.Group :=
  (show MonsterY443Derived ≃* CFSG.Open.MonsterY443Derived from MulEquiv.refl _).trans
    (CFSG.Sporadic.Bridge.Y443.commutatorMulEquiv.symm.trans
      (Classical.choice CFSG.Sporadic.Bridge.Y443.nonempty_mulEquiv))

end SymmetricSubgroupAsymptotics.CFSGAxiomTauCetiMonsterCarrier
