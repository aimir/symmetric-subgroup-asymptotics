import TauCeti.GroupTheory.SpecificGroups.CFSG.TypeC.Basic
import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiClassifiedLieFamilyEquivalences
import SymmetricSubgroupAsymptotics.SimpleGroups.Symplectic.TauCetiSymplecticElementaryBridge
import SymmetricSubgroupAsymptotics.SimpleGroups.Symplectic.CFSGSymplecticOriginalProjectiveEquivalence
import SymmetricSubgroupAsymptotics.External.CFSG.Parameters

/-! Direct actual classified-C to the literal historical C carrier.
Only the actual fixed-point comparison, genuine original source spanning,
and actual root-action range are used. In particular there is no source
simplicity, recognition, desired injectivity, or quantitative-packet input.
The target is definitionally CFSG.Models.C r (oldPrimePower q); importing
only Parameters avoids the other historical Lie-family definitions. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiUntwistedCOldModel
open TauCeti CFSG.Models.Chevalley

def oldPrimePower (q : TauCeti.PrimePower) : CFSG.PrimePower where
  prime := q.p
  exponent := q.exponent
  prime_isPrime := q.prime_p
  exponent_pos := q.exponent_pos

def familyParameter (d : TypeCLieIndex) : CFSG.PrimePower where
  prime := d.1.characteristic
  exponent := d.1.fieldExponent
  prime_isPrime := d.1.characteristic_prime
  exponent_pos := d.1.fieldExponent_pos

def familyEquiv (d : TypeCLieIndex) :
    d.Group ≃* Projective (CartanMatrix.C (d.carrierRank + 1)).transpose
      (familyParameter d).Field := by
  have hn : 3 ≤ d.carrierRank + 1 := by
    rw [d.carrierRank_add_one]
    exact d.three_le_rank
  change FixedPointCandidate d.steinberg ≃* _
  rw [d.steinberg_def, d.frobenius_def]
  exact (TauCetiSymplecticElementaryBridge.fixedCandidateEquivElementary
    d.carrierRank d.1.characteristic d.1.fieldExponent d.1.Closure
    d.1.fieldExponent_pos hn d.characteristic_ne_two).trans
      (CFSGSymplecticOriginalProjectiveEquivalence.projectiveEquivElementaryProjective
        (familyParameter d).Field d.carrierRank).symm

theorem canonical_rank (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (LieTypeIndex.C r q).Valid) :
    (TypeCLieIndex.of r q hv).carrierRank + 1 = r := by
  simpa only [TypeCLieIndex.of, ValidLieTypeIndex.rank,
    ValidLieTypeIndex.dynkinType, LieTypeIndex.dynkinType_C, DynkinType.rank_C]
    using (TypeCLieIndex.of r q hv).carrierRank_add_one

theorem canonical_parameter (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (LieTypeIndex.C r q).Valid) :
    familyParameter (TypeCLieIndex.of r q hv) = oldPrimePower q := by
  simp only [familyParameter, oldPrimePower, TypeCLieIndex.of,
    ValidLieTypeIndex.characteristic, LieTypeIndex.characteristic_C,
    ValidLieTypeIndex.fieldExponent, LieTypeIndex.fieldExponent_C]

/-- The actual classified constructor, with the same rank and field data,
is equivalent to exactly the old type-C projective Serre model. -/
def equiv (r : ℕ) (q : TauCeti.PrimePower) (hv : (LieTypeIndex.C r q).Valid) :
    ValidLieTypeIndex.Group (⟨LieTypeIndex.C r q, hv⟩ : ValidLieTypeIndex) ≃*
      Projective (CartanMatrix.C r).transpose (oldPrimePower q).Field := by
  have h := (TauCetiClassifiedLieFamilyEquivalences.typeCEquiv r q hv).trans
    (familyEquiv (TypeCLieIndex.of r q hv))
  have hr := canonical_rank r q hv
  have hp := canonical_parameter r q hv
  rw [hr, hp] at h
  exact h

def equivOfEq (d : ValidLieTypeIndex) (r : ℕ) (q : TauCeti.PrimePower)
    (hd : d.val = LieTypeIndex.C r q) :
    d.Group ≃* Projective (CartanMatrix.C r).transpose (oldPrimePower q).Field := by
  rcases d with ⟨d, hv⟩
  change d = LieTypeIndex.C r q at hd
  subst d
  exact equiv r q hv

theorem old_rank (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (LieTypeIndex.C r q).Valid) : 2 ≤ r := by
  have hr : 3 ≤ r := by
    simpa only [TypeCLieIndex.of, ValidLieTypeIndex.rank,
      ValidLieTypeIndex.dynkinType, LieTypeIndex.dynkinType_C, DynkinType.rank_C]
      using (TypeCLieIndex.of r q hv).three_le_rank
  omega

theorem old_small (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (LieTypeIndex.C r q).Valid) : r = 2 → (oldPrimePower q).order ≠ 2 := by
  have hr : 3 ≤ r := by
    simpa only [TypeCLieIndex.of, ValidLieTypeIndex.rank,
      ValidLieTypeIndex.dynkinType, LieTypeIndex.dynkinType_C, DynkinType.rank_C]
      using (TypeCLieIndex.of r q hv).three_le_rank
  intro he
  omega

end SymmetricSubgroupAsymptotics.TauCetiUntwistedCOldModel
