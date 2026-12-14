import TauCeti.Algebra.Lie.SpecialLinear.StandardCarrier.Equivalence
import TauCeti.Algebra.Lie.SpecialLinear.StandardCarrier.UnitaryFixedPoints
import TauCeti.Algebra.Lie.SpecialLinear.StandardCarrier.FixedPoints
import TauCeti.GroupTheory.FixedPointCandidate

/-! The ACTUAL graph-Frobenius candidate as a signed special-unitary fixed
group, retaining the fixed group, its derived subgroup and its own full centre.
No perfectness, simplicity, old Serre recognition or group order is assumed.
The Gram matrix is the pinned signed reversal, not silently the identity. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiUnitarySignedFixedCandidate
open TauCeti

abbrev SL (r : ℕ) (F : Type) [Field F] :=
  Matrix.SpecialLinearGroup (Fin (r+1)) F

def graphFrobenius (r p e : ℕ) (F : Type) [Field F] [ExpChar F p] : SL r F →* SL r F :=
  (Matrix.SpecialLinearGroup.typeAGraphAutomorphism r F).toMonoidHom.comp
    (Matrix.SpecialLinearGroup.map (iterateFrobenius F p e))

theorem graphFrobenius_apply (r p e : ℕ) (F : Type) [Field F] [ExpChar F p]
    (g : SL r F) :
    graphFrobenius r p e F g = Matrix.SpecialLinearGroup.typeAGraphAutomorphism r F
      (Matrix.SpecialLinearGroup.map (iterateFrobenius F p e) g) := rfl

abbrev SignedSU (r p e : ℕ) (F : Type) [Field F] [ExpChar F p] :=
  ↥(fixedSubgroup (graphFrobenius r p e F))

theorem carrier_intertwines (r p e : ℕ) (F : Type) [Field F] [ExpChar F p] :
    (SlStd.specialLinearMulEquiv r (K := F)).toMonoidHom.comp
        (SlStd.twistedFrobenius r p e F) =
      (graphFrobenius r p e F).comp
        (SlStd.specialLinearMulEquiv r (K := F)).toMonoidHom := by
  apply MonoidHom.ext
  intro g
  change SlStd.specialLinearMulEquiv r (SlStd.twistedFrobenius r p e F g) =
    graphFrobenius r p e F (SlStd.specialLinearMulEquiv r g)
  rw [SlStd.twistedFrobenius_apply,
    SlStd.specialLinearMulEquiv_graphAutomorphismPoints,
    SlStd.specialLinearMulEquiv_frobenius, graphFrobenius_apply]

def fixedEquiv (r p e : ℕ) (F : Type) [Field F] [ExpChar F p] :
    ↥(fixedSubgroup (SlStd.twistedFrobenius r p e F)) ≃* SignedSU r p e F :=
  fixedSubgroupCongr (SlStd.specialLinearMulEquiv r) (carrier_intertwines r p e F)

theorem fixedEquiv_coe (r p e : ℕ) (F : Type) [Field F] [ExpChar F p]
    (g : ↥(fixedSubgroup (SlStd.twistedFrobenius r p e F))) :
    (fixedEquiv r p e F g : SL r F)=SlStd.specialLinearMulEquiv r (g : SlStd.points r F) :=
  coe_fixedSubgroupCongr_apply _ _ g

def candidateEquiv (r p e : ℕ) (F : Type) [Field F] [ExpChar F p] :
    FixedPointCandidate (SlStd.twistedFrobenius r p e F) ≃*
      DerivedCentralQuotient (SignedSU r p e F) :=
  FixedPointCandidate.congr (SlStd.specialLinearMulEquiv r) (carrier_intertwines r p e F)

/-- Exact pinned Gram equation. It is Hermitian in even rank and generally
skew-Hermitian in odd rank; no form-standardization theorem is smuggled in. -/
theorem fixed_iff_isometry (r p e : ℕ) (F : Type) [Field F] [ExpChar F p]
    (g : SlStd.points r F) :
    g ∈ fixedSubgroup (SlStd.twistedFrobenius r p e F) ↔
      (((g : Matrix.GeneralLinearGroup (Fin (r+1)) F) :
          Matrix (Fin (r+1)) (Fin (r+1)) F).map (· ^ p ^ e)).transpose *
        (typeAGraphConjugator r F : Matrix (Fin (r+1)) (Fin (r+1)) F) *
        ((g : Matrix.GeneralLinearGroup (Fin (r+1)) F) :
          Matrix (Fin (r+1)) (Fin (r+1)) F) =
        (typeAGraphConjugator r F : Matrix (Fin (r+1)) (Fin (r+1)) F) := by
  rw [mem_fixedSubgroup]
  exact SlStd.twistedFrobenius_eq_self_iff_transpose_mul_conjugator_mul_eq r p e F g

end SymmetricSubgroupAsymptotics.TauCetiUnitarySignedFixedCandidate
