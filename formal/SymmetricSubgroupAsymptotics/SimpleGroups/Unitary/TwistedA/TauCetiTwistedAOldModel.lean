import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.TwistedA.TauCetiTwistedAClassificationMatrix
import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.TauCetiUnitaryNaturalOldModel
import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiUntwistedAOldModel

/-! Constructor-retaining recognition of the actual graph-twisted-A
classification carrier. All field changes are genuine coefficient maps;
the final quotient uses the derived subgroup's own full centre. In particular
no simplicity of the historical integral-Serre model is an input. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiTwistedAOldModel
open TauCeti TauCetiUnitarySignedFixedCandidate TauCetiUnitaryQuadraticDescent
open TauCetiUnitaryNaturalSignedComparison TauCetiUnitaryNaturalOldModel

def signedSUFieldEquiv (r p e : ℕ) {F K : Type} [Field F] [Field K]
    [ExpChar F p] [ExpChar K p] (f : F ≃+* K) :
    SignedSU r p e F ≃* SignedSU r p e K := by
  apply MulEquiv.ofBijective (fixedMap r p e f.toRingHom)
  refine ⟨fixedMap_injective r p e _ f.injective,?_⟩
  intro g
  refine ⟨fixedMap r p e f.symm.toRingHom g,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  exact f.apply_symm_apply (g.val.val i j)

def candidateToNatural (r : ℕ) (q : CFSG.PrimePower)
    (L : Type) [Field L] [IsAlgClosed L] [CharP L q.prime] :
    FixedPointCandidate (SlStd.twistedFrobenius r q.prime q.exponent L) ≃*
      DerivedCentralQuotient (CFSGTwistedAUpperUnipotent.naturalFixed r q) := by
  let f : ↥(quadraticField q.prime q.exponent L) ≃+* q.Extension 2 :=
    FrobeniusFixedSubfieldGaloisEquivalence.fieldEquiv q.prime (2*q.exponent)
      (by have := q.exponent_pos; omega) (quadraticField q.prime q.exponent L)
      (fun _ => Iff.rfl)
  exact (candidateQuadraticEquiv r q.prime q.exponent L).trans
    (DerivedCentralQuotient.congr
      ((signedSUFieldEquiv r q.prime q.exponent f).trans
        (naturalFixedEquivSignedSU r q).symm))

def candidateToOld (r : ℕ) (q : CFSG.PrimePower) (hr : 2 ≤ r)
    (hq : r=2 → 3 ≤ q.order)
    (L : Type) [Field L] [IsAlgClosed L] [CharP L q.prime] :
    FixedPointCandidate (SlStd.twistedFrobenius r q.prime q.exponent L) ≃*
      CFSG.Models.TwistedA r q :=
  (candidateToNatural r q L).trans (derivedCentreEquivOld q r hr hq)

def familyEquivOld (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (LieTypeIndex.twistedA r q).Valid) :
    (TypeALieIndex.ofTwistedA r q hv).Group ≃*
      CFSG.Models.TwistedA r (TauCetiUntwistedAOldModel.oldPrimePower q) := by
  let qo := TauCetiUntwistedAOldModel.oldPrimePower q
  have hrange : 2 ≤ r ∧ (r=2 → 3 ≤ q.card) := hv.1
  change FixedPointCandidate (TypeALieIndex.ofTwistedA r q hv).steinberg ≃* _
  rw [TypeALieIndex.steinberg_ofTwistedA]
  exact candidateToOld r qo hrange.1 hrange.2
    (TypeALieIndex.ofTwistedA r q hv).1.Closure

def classifiedEquivOld (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (LieTypeIndex.twistedA r q).Valid) :
    ValidLieTypeIndex.Group (⟨LieTypeIndex.twistedA r q,hv⟩ : ValidLieTypeIndex) ≃*
      CFSG.Models.TwistedA r (TauCetiUntwistedAOldModel.oldPrimePower q) :=
  (TauCetiTwistedAClassificationMatrix.familyEquiv r q hv).trans (familyEquivOld r q hv)

def classifiedEquivOfEq (d : ValidLieTypeIndex) (r : ℕ) (q : TauCeti.PrimePower)
    (hd : d.val=LieTypeIndex.twistedA r q) :
    ValidLieTypeIndex.Group d ≃*
      CFSG.Models.TwistedA r (TauCetiUntwistedAOldModel.oldPrimePower q) := by
  rcases d with ⟨d,hv⟩
  change d=LieTypeIndex.twistedA r q at hd
  subst d
  exact classifiedEquivOld r q hv

end SymmetricSubgroupAsymptotics.TauCetiTwistedAOldModel
