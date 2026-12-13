import TauCeti.GroupTheory.SpecificGroups.CFSG.TypeA.Basic
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.TauCetiSpecialLinearFixedCandidate
import SymmetricSubgroupAsymptotics.External.CFSG.Parameters

/-! Parameter-level adapter for the actual untwisted-A classification carrier.
The target is definitionally the old CFSG.Models.A. Importing only Parameters
keeps all other old-model definitions outside this bridge's dependency closure. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiUntwistedAOldModel

def oldPrimePower (q : TauCeti.PrimePower) : CFSG.PrimePower where
  prime := q.p
  exponent := q.exponent
  prime_isPrime := q.prime_p
  exponent_pos := q.exponent_pos

/-- This is an actual carrier equivalence, not just equality of group orders
or a correspondence of family labels. The right-hand carrier is exactly the
old `CFSG.Models.A r (oldPrimePower q)` abbreviation. -/
def equiv (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.A r q).Valid) :
    (TauCeti.TypeALieIndex.ofA r q hv).Group ≃*
      Matrix.ProjectiveSpecialLinearGroup (Fin (r+1)) (oldPrimePower q).Field := by
  letI : Fact q.p.Prime := ⟨q.prime_p⟩
  have hrange : 1 ≤ r ∧ (r=1 → 4 ≤ q.card) := hv.1
  have hRegular : 2 ≤ r ∨ 4 ≤ q.p^q.exponent := by
    by_cases hr : 2 ≤ r
    · exact Or.inl hr
    · exact Or.inr (hrange.2 (by omega))
  change TauCeti.FixedPointCandidate (TauCeti.TypeALieIndex.ofA r q hv).steinberg ≃* _
  rw [TauCeti.TypeALieIndex.steinberg_ofA]
  exact TauCetiSpecialLinearFixedCandidate.fixedCandidateToGaloisField r q.p q.exponent
    (TauCeti.TypeALieIndex.ofA r q hv).1.Closure q.exponent_pos hRegular

end SymmetricSubgroupAsymptotics.TauCetiUntwistedAOldModel
