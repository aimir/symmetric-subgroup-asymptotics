import SymmetricSubgroupAsymptotics.Assembly.TauCetiTwistedE6OriginalAdjointFixed
import CFSG.Adapters.TauCetiExceptional.TwistedE6Push
import Lean.Elab.Tactic.Omega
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
import CFSG.Adapters.TauCetiExceptional.TwistedE6Carrier
import CFSG.Adapters.TauCetiExceptional.TwistedE6Dual
import CFSG.Adapters.TauCetiExceptional.EvenE6d
import CFSG.Adapters.TauCetiExceptional.EvenInterface
import CFSG.Adapters.TauCetiExceptional.EvenBridgeTwistedE6

/-! The ACTUAL validated graph-twisted E6 classifier carrier is equivalent
to the literal OLD TwistedE6 derived/full-centre model. The old source
comparison is constructed from genuine integral source/root transport;
the native odd/even bridge includes the actual algebraic-closure fixed
point and field-descent proof. No carrier, target-perfectness or
recognition callback occurs. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiTwistedE6OldModel
open TauCeti

def oldPrimePower (q : TauCeti.PrimePower) : CFSG.PrimePower where
  prime := q.p
  exponent := q.exponent
  prime_isPrime := q.prime_p
  exponent_pos := q.exponent_pos

private theorem card_extension (q : TauCeti.PrimePower) :
    Nat.card ((oldPrimePower q).Extension 2) =
      q.card ^ CFSG.Blueprint.Chevalley.TwistTag.E6.order := by
  letI : Fact q.p.Prime := ⟨q.prime_p⟩
  change Nat.card (GaloisField q.p (2 * q.exponent)) = q.card ^ 2
  rw [GaloisField.card q.p (2 * q.exponent) (by have h := q.exponent_pos; omega)]
  change q.p ^ (2 * q.exponent) = (q.p ^ q.exponent) ^ 2
  rw [← pow_mul]
  congr 1
  omega

/-- Exact native classifier carrier to the ORIGINAL ordinary twisted-E6
model, retaining the specified field and valid-index witness. -/
def equiv (q : TauCeti.PrimePower) (hv : (LieTypeIndex.twistedE6 q).Valid) :
    ValidLieTypeIndex.Group (⟨LieTypeIndex.twistedE6 q, hv⟩ : ValidLieTypeIndex) ≃*
      CFSG.Models.TwistedE6 (oldPrimePower q) := by
  let K := (oldPrimePower q).Extension 2
  let sigma := CFSGSerreOrdinaryTwists.definingFieldAutomorphism (oldPrimePower q) 2
  have hK : Nat.card K = q.card ^ CFSG.Blueprint.Chevalley.TwistTag.E6.order :=
    card_extension q
  have hSigma : ∀ c : K, sigma.toRingHom c = c ^ q.card := fun c => rfl
  have he : Nonempty (CFSG.Blueprint.DerivedCentralQuotient
      (CFSG.Blueprint.twistedFixedGroup .E6 K sigma.toRingHom) ≃*
        ValidLieTypeIndex.Group (⟨LieTypeIndex.twistedE6 q, hv⟩ : ValidLieTypeIndex)) := by
    by_cases hp : q.p = 2
    · exact CFSG.TauCetiBridge.Even.twistedBridgeEven_twistedE6 q hv hp K hK
        sigma.toRingHom hSigma
    · exact CFSG.TauCetiBridge.Twisted.twistedBridge_twistedE6 q hv hp K hK
        sigma.toRingHom hSigma
  exact (Classical.choice he).symm.trans
    (TauCetiTwistedE6OriginalAdjointFixed.derivedCenterEquiv (oldPrimePower q)).symm

/-- Validated-index dispatch form. No identity of historical and native
constructors is presumed. -/
def equivOfEq (d : ValidLieTypeIndex) (q : TauCeti.PrimePower)
    (hd : d.val = LieTypeIndex.twistedE6 q) :
    d.Group ≃* CFSG.Models.TwistedE6 (oldPrimePower q) := by
  rcases d with ⟨d, hv⟩
  change d = LieTypeIndex.twistedE6 q at hd
  subst d
  exact equiv q hv

end SymmetricSubgroupAsymptotics.TauCetiTwistedE6OldModel
