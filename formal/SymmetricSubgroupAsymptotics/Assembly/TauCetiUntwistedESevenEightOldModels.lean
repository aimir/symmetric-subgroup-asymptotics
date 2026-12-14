import SymmetricSubgroupAsymptotics.Assembly.TauCetiESevenEightOriginalAxiomProjective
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
import CFSG.Adapters.TauCetiExceptional.BridgeE8
import CFSG.Adapters.TauCetiExceptional.EvenBridgeE8

/-! ACTUAL validated E7 minuscule/Steinberg and E8 Geck/Steinberg
candidates versus the literal historical projective Serre models. The
actual upstream odd/even characteristic bridges and the common original
source installer are composed explicitly. No old-Simple, classification,
source faithfulness, model-recognition or quantitative premise is used. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiUntwistedESevenEightOldModels
open TauCeti CFSG.Models.Chevalley

def oldPrimePower (q : TauCeti.PrimePower) : CFSG.PrimePower where
  prime := q.p
  exponent := q.exponent
  prime_isPrime := q.prime_p
  exponent_pos := q.exponent_pos

theorem card_field (q : TauCeti.PrimePower) : Nat.card (oldPrimePower q).Field = q.card :=
  (CFSG.PrimePower.card_field (oldPrimePower q)).trans rfl

def E7 (q : TauCeti.PrimePower) (hv : (LieTypeIndex.E7 q).Valid) :
    ValidLieTypeIndex.Group (⟨LieTypeIndex.E7 q, hv⟩ : ValidLieTypeIndex) ≃*
      Projective CartanMatrix.E₇ (oldPrimePower q).Field := by
  let K := (oldPrimePower q).Field
  have hK : Nat.card K = q.card := card_field q
  have he : Nonempty (CFSG.Blueprint.AdjointQuotient .E7 K ≃*
      ValidLieTypeIndex.Group (⟨LieTypeIndex.E7 q, hv⟩ : ValidLieTypeIndex)) := by
    by_cases hp : q.p = 2
    · exact CFSG.TauCetiBridge.Even.untwistedBridgeEven_E7 q hv hp K hK
    · exact CFSG.TauCetiBridge.untwistedBridge_E7 q hv hp K hK
  exact (Classical.choice he).symm.trans (TauCetiESevenEightOriginalAxiomProjective.E7 K).symm

def E8 (q : TauCeti.PrimePower) (hv : (LieTypeIndex.E8 q).Valid) :
    ValidLieTypeIndex.Group (⟨LieTypeIndex.E8 q, hv⟩ : ValidLieTypeIndex) ≃*
      Projective CartanMatrix.E₈ (oldPrimePower q).Field := by
  let K := (oldPrimePower q).Field
  have hK : Nat.card K = q.card := card_field q
  have he : Nonempty (CFSG.Blueprint.AdjointQuotient .E8 K ≃*
      ValidLieTypeIndex.Group (⟨LieTypeIndex.E8 q, hv⟩ : ValidLieTypeIndex)) := by
    by_cases hp : q.p = 2
    · exact CFSG.TauCetiBridge.Even.untwistedBridgeEven_E8 q hv hp K hK
    · exact CFSG.TauCetiBridge.untwistedBridge_E8 q hv hp K hK
  exact (Classical.choice he).symm.trans (TauCetiESevenEightOriginalAxiomProjective.E8 K).symm

def E7OfEq (d : ValidLieTypeIndex) (q : TauCeti.PrimePower) (hd : d.val = LieTypeIndex.E7 q) :
    d.Group ≃* Projective CartanMatrix.E₇ (oldPrimePower q).Field := by
  rcases d with ⟨d, hv⟩
  change d = LieTypeIndex.E7 q at hd
  subst d
  exact E7 q hv

def E8OfEq (d : ValidLieTypeIndex) (q : TauCeti.PrimePower) (hd : d.val = LieTypeIndex.E8 q) :
    d.Group ≃* Projective CartanMatrix.E₈ (oldPrimePower q).Field := by
  rcases d with ⟨d, hv⟩
  change d = LieTypeIndex.E8 q at hd
  subst d
  exact E8 q hv

end SymmetricSubgroupAsymptotics.TauCetiUntwistedESevenEightOldModels
