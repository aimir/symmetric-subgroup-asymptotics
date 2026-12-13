import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiUniformE6OriginalAxiomProjective
import SymmetricSubgroupAsymptotics.External.CFSG.Parameters
import CFSG.Adapters.TauCetiExceptional.MinusculeBridgeE
import CFSG.Adapters.TauCetiExceptional.BigCellG2Three
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGEvenFiniteFieldFrobeniusNarrowE
import CFSG.Adapters.TauCetiExceptional.EvenDegree
import CFSG.Adapters.TauCetiExceptional.EvenConj
import CFSG.Adapters.TauCetiExceptional.BigCellEndgameE
import CFSG.Adapters.TauCetiExceptional.EvenTail
import CFSG.Adapters.TauCetiExceptional.TwistedIsogeny
import CFSG.LieType.Chevalley.G2FieldFourEvenSimplePairs
import CFSG.Adapters.TauCetiExceptional.EvenBlockEndgame
import CFSG.Adapters.TauCetiExceptional.EvenMono
import CFSG.Adapters.TauCetiExceptional.BridgeTransport
import CFSG.Adapters.TauCetiExceptional.MinusculeBlock
import CFSG.Adapters.TauCetiExceptional.MinusculeTransfer
import CFSG.Adapters.TauCetiExceptional.EvenMinuscule
import CFSG.Adapters.TauCetiExceptional.EvenInterface
import CFSG.Adapters.TauCetiExceptional.EvenBridgeE6E7

/-! The ACTUAL classified native E6 minuscule/Steinberg candidate is
transported to the ORIGINAL old E6 projective Serre model. The genuine
upstream odd/even characteristic bridges cover every prime; the actual
root-coordinate and full-centre comparisons are proved internally.
No source simplicity, model recognition or quantitative callback is used. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiUntwistedE6OldModel
open TauCeti CFSG.Models.Chevalley

def oldPrimePower (q : TauCeti.PrimePower) : CFSG.PrimePower where
  prime := q.p
  exponent := q.exponent
  prime_isPrime := q.prime_p
  exponent_pos := q.exponent_pos

private theorem card_field (q : TauCeti.PrimePower) :
    Nat.card (oldPrimePower q).Field = q.card := by
  exact (CFSG.PrimePower.card_field (oldPrimePower q)).trans rfl

/-- Actual native classifier carrier to exactly the historical E6 source,
retaining the same field order and the actual valid-index witness. -/
def equiv (q : TauCeti.PrimePower) (hv : (LieTypeIndex.E6 q).Valid) :
    ValidLieTypeIndex.Group (⟨LieTypeIndex.E6 q, hv⟩ : ValidLieTypeIndex) ≃*
      Projective CartanMatrix.E₆ (oldPrimePower q).Field := by
  let K := (oldPrimePower q).Field
  have hK : Nat.card K = q.card := card_field q
  have he : Nonempty (CFSG.Blueprint.AdjointQuotient .E6 K ≃*
      ValidLieTypeIndex.Group (⟨LieTypeIndex.E6 q, hv⟩ : ValidLieTypeIndex)) := by
    by_cases hp : q.p = 2
    · exact CFSG.TauCetiBridge.Even.untwistedBridgeEven_E6 q hv hp K hK
    · exact CFSG.TauCetiBridge.untwistedBridge_E6 q hv hp K hK
  exact (Classical.choice he).symm.trans
    (TauCetiUniformE6OriginalAxiomProjective.originalProjectiveEquivAxiom K).symm

/-- Subtype-preserving dispatcher form, without assuming a native/old
constructor identity. -/
def equivOfEq (d : ValidLieTypeIndex) (q : TauCeti.PrimePower)
    (hd : d.val = LieTypeIndex.E6 q) :
    d.Group ≃* Projective CartanMatrix.E₆ (oldPrimePower q).Field := by
  rcases d with ⟨d, hv⟩
  change d = LieTypeIndex.E6 q at hd
  subst d
  exact equiv q hv

end SymmetricSubgroupAsymptotics.TauCetiUntwistedE6OldModel
