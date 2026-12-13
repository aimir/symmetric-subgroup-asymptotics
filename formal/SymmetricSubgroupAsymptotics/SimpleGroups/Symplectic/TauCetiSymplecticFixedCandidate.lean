import TauCeti.Algebra.Lie.Symplectic.StandardCarrier.FixedPoints
import TauCeti.Algebra.Lie.Symplectic.StandardCarrier.Generation
import TauCeti.GroupTheory.FixedPointCandidate
import SymmetricSubgroupAsymptotics.SimpleGroups.Symplectic.TauCetiSymplecticPerfect
import SymmetricSubgroupAsymptotics.GroupTheory.DerivedCenterSandwichEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.FrobeniusFixedSubfieldGaloisEquivalence

/-! Actual type-C fixed-point candidate to the classical symplectic group
modulo its full centre. Upstream proves points=Sp over a field. This is NOT
an equivalence to the old Serre-model C: that final comparison still needs
an unconditional central-kernel theorem, not old-model simplicity. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiSymplecticFixedCandidate
open TauCeti

/-- Entrywise field equivalence of the actual Fin-indexed symplectic subgroups. -/
def fieldEquiv (m : ℕ) {F K : Type*} [Field F] [Field K] (e : F ≃+* K) :
    GLSymplecticFin m F ≃* GLSymplecticFin m K where
  toFun := GLSymplecticFin.map m F e.toRingHom
  invFun := GLSymplecticFin.map m K e.symm.toRingHom
  left_inv g := by
    apply Subtype.ext
    simp only [GLSymplecticFin.coe_map]
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    simp only [Matrix.GeneralLinearGroup.map_apply]
    exact e.symm_apply_apply _
  right_inv g := by
    apply Subtype.ext
    simp only [GLSymplecticFin.coe_map]
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    simp only [Matrix.GeneralLinearGroup.map_apply]
    exact e.apply_symm_apply _
  map_mul' g h := (GLSymplecticFin.map m F e.toRingHom).map_mul g h

/-- The actual Frobenius-fixed carrier, read as classical symplectic matrices
with coefficients in the actual fixed field. -/
def fixedSymplecticEquiv (n p e : ℕ) (L : Type*) [Field L] [ExpChar L p] :
    fixedSubgroup (SpStd.frobenius n p e L) ≃*
      GLSymplecticFin (n+1) ↥(frobeniusFixedSubfield L p e) := by
  letI : Field ↥(frobeniusFixedSubring L p e) :=
    (inferInstance : Field ↥(frobeniusFixedSubfield L p e))
  exact (SpStd.pointsMulEquivFixedSubgroupFrobenius n p e L).symm.trans
    (SpStd.pointsMulEquivGLSymplecticFin n ↥(frobeniusFixedSubring L p e))

/-- Complete actual candidate to the full-centre classical symplectic quotient
in odd characteristic and rank>=3. No source/target group order, simplicity,
Serre injectivity or model recognition is assumed. -/
def fixedCandidateToClassical (n p e : ℕ) (L : Type*) [Field L] [IsAlgClosed L]
    [Fact p.Prime] [CharP L p] (he : 0<e) (hn : 3 ≤ n+1) (hp : p ≠ 2) :
    FixedPointCandidate (SpStd.frobenius n p e L) ≃*
      GLSymplecticFin (n+1) (GaloisField p e) ⧸
        Subgroup.center (GLSymplecticFin (n+1) (GaloisField p e)) := by
  have hTwo : (2 : GaloisField p e) ≠ 0 := by
    intro hzero
    have hdiv : p ∣ 2 := (CharP.cast_eq_zero_iff (GaloisField p e) p 2).mp hzero
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hdiv)
  let eField := FrobeniusFixedSubfieldGaloisEquivalence.fieldEquiv p e he
    (frobeniusFixedSubfield L p e) (fun _ => Iff.rfl)
  let eGroup := (fixedSymplecticEquiv n p e L).trans (fieldEquiv (n+1) eField)
  letI : Group.IsPerfect (GLSymplecticFin (n+1) (GaloisField p e)) :=
    ⟨TauCetiSymplecticPerfect.commutator_eq_top (n+1) hn hTwo⟩
  exact DerivedCenterSandwichEquivalence.ofPerfectTarget eGroup

end SymmetricSubgroupAsymptotics.TauCetiSymplecticFixedCandidate
