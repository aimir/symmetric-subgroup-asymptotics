import TauCeti.Algebra.Lie.SpecialLinear.StandardCarrier.FixedPoints
import TauCeti.GroupTheory.FixedPointCandidate
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.SpecialLinearPerfectSandwich
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.SpecialLinearFieldEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.FrobeniusFixedSubfieldGaloisEquivalence

/-! The actual pinned TauCeti carrier points over a field ARE SL, by the
upstream FieldPoints/Equivalence theorems. The upstream fixed-point equivalence
then identifies the actual Frobenius-fixed group with literal SL over its fixed
subfield. No local reconstruction of root coordinates or generation is used. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiSpecialLinearFixedCandidate
open TauCeti

/-- Exact actual fixed-point group, retaining the upstream coefficient-preserving
map and the original Frobenius. No finiteness or simplicity is required. -/
def fixedSpecialLinearEquiv (r p e : ℕ) (L : Type*) [Field L] [ExpChar L p] :
    fixedSubgroup (SlStd.frobenius r p e L) ≃*
      Matrix.SpecialLinearGroup (Fin (r+1)) ↥(frobeniusFixedSubfield L p e) :=
  (SlStd.specialLinearMulEquivFixedSubgroupFrobenius (K := L) r p e).symm

/-- Complete actual fixed-point candidate to literal PSL over the old finite
field. The valid rank-one branch is included through finite-field SL perfectness.
Every group and centre in this composition is the full actual carrier/centre. -/
def fixedCandidateToGaloisField (r p e : ℕ) (L : Type*) [Field L]
    [IsAlgClosed L] [Fact p.Prime] [CharP L p] (he : 0<e)
    (hRegular : 2 ≤ r ∨ 4 ≤ p^e) :
    FixedPointCandidate (SlStd.frobenius r p e L) ≃*
      Matrix.ProjectiveSpecialLinearGroup (Fin (r+1)) (GaloisField p e) := by
  let K := frobeniusFixedSubfield L p e
  have hcard : Nat.card K=p^e :=
    FrobeniusFixedSubfieldGaloisEquivalence.card_eq p e he K (fun _ => Iff.rfl)
  have hpos : 0 < Nat.card K := by
    rw [hcard]
    exact pow_pos (Fact.out : p.Prime).pos e
  letI : Finite K := (Nat.card_pos_iff.mp hpos).2
  letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (r+1)) K) := by
    constructor
    rcases hRegular with hr | hq
    · exact SpecialLinearPerfectSandwich.commutator_eq_top_of_dimension (r+1) (by omega)
    · exact SpecialLinearPerfectSandwich.commutator_eq_top_of_field_card (r+1)
        (hcard.symm ▸ hq)
  let fieldIso : K ≃+* GaloisField p e :=
    FrobeniusFixedSubfieldGaloisEquivalence.fieldEquiv p e he K (fun _ => Iff.rfl)
  exact (DerivedCenterSandwichEquivalence.ofPerfectTarget
    (fixedSpecialLinearEquiv r p e L)).trans
      (SpecialLinearFieldEquivalence.projectiveSpecialLinear fieldIso)

end SymmetricSubgroupAsymptotics.TauCetiSpecialLinearFixedCandidate
