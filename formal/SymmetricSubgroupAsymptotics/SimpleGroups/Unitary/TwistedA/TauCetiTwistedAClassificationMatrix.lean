import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiClassifiedLieFamilyEquivalences
import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.TauCetiUnitaryQuadraticDescent

/-! Retain the ACTUAL validated twisted-A constructor throughout descent to
signed unitary matrices over its actual quadratic fixed field. There is no
old integral-Serre comparison and no assumed simplicity of another carrier. -/

set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiTwistedAClassificationMatrix
open TauCeti TauCetiUnitarySignedFixedCandidate TauCetiUnitaryQuadraticDescent

private instance parameterPrime (q : PrimePower) : Fact q.p.Prime := ⟨q.prime_p⟩

private instance closureExpChar (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.twistedA r q).Valid) :
    ExpChar (TypeALieIndex.ofTwistedA r q hv).1.Closure q.p := by
  have h : ExpChar (TypeALieIndex.ofTwistedA r q hv).1.Closure
      (TypeALieIndex.ofTwistedA r q hv).1.characteristic := inferInstance
  simpa only [TypeALieIndex.ofTwistedA, ValidLieTypeIndex.characteristic,
    LieTypeIndex.characteristic_twistedA] using h

theorem assembled_steinberg_twistedA (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.twistedA r q).Valid) :
    ValidLieTypeIndex.steinberg (⟨LieTypeIndex.twistedA r q,hv⟩ : ValidLieTypeIndex) =
      GraphTwistedIndex.steinberg
        ⟨⟨LieTypeIndex.twistedA r q,hv⟩,
          by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩ :=
  TauCetiClassifiedLieFamilyEquivalences.steinberg_twistedA r q hv

def familyEquiv (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.twistedA r q).Valid) :
    ValidLieTypeIndex.Group (⟨LieTypeIndex.twistedA r q,hv⟩ : ValidLieTypeIndex) ≃*
      (TypeALieIndex.ofTwistedA r q hv).Group :=
  TauCetiClassifiedLieFamilyEquivalences.twistedAEquiv r q hv

/-- Actual full-centre derived candidate, with its genuine quadratic field
and pinned signed Gram form. It is not silently replaced by standard PSU. -/
def canonicalEquiv (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.twistedA r q).Valid) :
    ValidLieTypeIndex.Group (⟨LieTypeIndex.twistedA r q,hv⟩ : ValidLieTypeIndex) ≃*
      DerivedCentralQuotient (SignedSU r q.p q.exponent
        ↥(quadraticField q.p q.exponent (TypeALieIndex.ofTwistedA r q hv).1.Closure)) := by
  letI : Fact q.p.Prime := ⟨q.prime_p⟩
  refine (familyEquiv r q hv).trans ?_
  change FixedPointCandidate (TypeALieIndex.ofTwistedA r q hv).steinberg ≃* _
  rw [TypeALieIndex.steinberg_ofTwistedA]
  exact candidateQuadraticEquiv r q.p q.exponent (TypeALieIndex.ofTwistedA r q hv).1.Closure

theorem canonical_finite (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.twistedA r q).Valid) :
    Finite (ValidLieTypeIndex.Group (⟨LieTypeIndex.twistedA r q,hv⟩ : ValidLieTypeIndex)) := by
  letI : Fact q.p.Prime := ⟨q.prime_p⟩
  letI : Finite (TypeALieIndex.ofTwistedA r q hv).Group := by
    change Finite (FixedPointCandidate (TypeALieIndex.ofTwistedA r q hv).steinberg)
    rw [TypeALieIndex.steinberg_ofTwistedA]
    exact actual_candidate_finite q.p q.exponent r q.exponent_pos
  exact Finite.of_equiv (TypeALieIndex.ofTwistedA r q hv).Group
    (familyEquiv r q hv).symm.toEquiv

/-- An unconditional numerical bound on this exact validated carrier. -/
theorem canonical_card_le_matrix_space (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.twistedA r q).Valid) :
    Nat.card (ValidLieTypeIndex.Group (⟨LieTypeIndex.twistedA r q,hv⟩ : ValidLieTypeIndex)) ≤
      (q.p^(2*q.exponent))^((r+1)*(r+1)) := by
  letI : Fact q.p.Prime := ⟨q.prime_p⟩
  rw [Nat.card_congr (familyEquiv r q hv).toEquiv]
  change Nat.card (FixedPointCandidate (TypeALieIndex.ofTwistedA r q hv).steinberg) ≤ _
  rw [TypeALieIndex.steinberg_ofTwistedA]
  exact actual_candidate_card_le_matrix_space q.p q.exponent r q.exponent_pos

def equivOfEq (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower)
    (hd : d.val=LieTypeIndex.twistedA r q) :
    ValidLieTypeIndex.Group d ≃* DerivedCentralQuotient (SignedSU r q.p q.exponent
      ↥(quadraticField q.p q.exponent
        (TypeALieIndex.ofTwistedA r q (hd ▸ d.property)).1.Closure)) := by
  rcases d with ⟨d,hv⟩
  change d=LieTypeIndex.twistedA r q at hd
  subst d
  exact canonicalEquiv r q hv

end SymmetricSubgroupAsymptotics.TauCetiTwistedAClassificationMatrix
