import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.TauCetiUnitarySignedFixedCandidate
import SymmetricSubgroupAsymptotics.SimpleGroups.FrobeniusFixedSubfieldGaloisEquivalence
import CFSG.LocalAnalysis.ComponentInitial.LinearUnitaryField
import Mathlib.Tactic.Ring

/-! Coefficient-preserving descent of the ACTUAL graph-Frobenius fixed group
to the actual quadratic Frobenius-fixed subfield. No simplicity, perfectness,
unitary group recognition or order assumption is required. The derived full-
centre candidate is transported only after the fixed-group equivalence. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiUnitaryQuadraticDescent
open TauCeti TauCetiUnitarySignedFixedCandidate

theorem toGL_map (r : ℕ) {F K : Type} [Field F] [Field K]
    (f : F →+* K) (g : SL r F) :
    Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map f g) =
      Matrix.GeneralLinearGroup.map f (Matrix.SpecialLinearGroup.toGL g) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rfl

theorem mapSL_injective (r : ℕ) {F K : Type} [Field F] [Field K]
    (f : F →+* K) (hf : Function.Injective f) :
    Function.Injective (Matrix.SpecialLinearGroup.map (n := Fin (r+1)) f) := by
  intro g h he
  apply Subtype.ext
  ext i j
  apply hf
  have hh := congrArg (fun z : SL r K => z.val i j) he
  change f (g.val i j)=f (h.val i j) at hh
  exact hh

theorem map_graph (r : ℕ) {F K : Type} [Field F] [Field K]
    (f : F →+* K) (g : SL r F) :
    Matrix.SpecialLinearGroup.map f (Matrix.SpecialLinearGroup.typeAGraphAutomorphism r F g) =
      Matrix.SpecialLinearGroup.typeAGraphAutomorphism r K
        (Matrix.SpecialLinearGroup.map f g) := by
  apply Matrix.SpecialLinearGroup.toGL_injective
  simp only [toGL_map, Matrix.SpecialLinearGroup.toGL_typeAGraphAutomorphism,
    TauCeti.map_typeAGraphAutomorphism]

theorem map_graphFrobenius (r p e : ℕ) {F K : Type} [Field F] [Field K]
    [ExpChar F p] [ExpChar K p] (f : F →+* K) (g : SL r F) :
    Matrix.SpecialLinearGroup.map f (graphFrobenius r p e F g) =
      graphFrobenius r p e K (Matrix.SpecialLinearGroup.map f g) := by
  rw [graphFrobenius_apply, graphFrobenius_apply, map_graph]
  congr 1
  apply Subtype.ext
  ext i j
  change f (iterateFrobenius F p e (g.val i j)) =
    iterateFrobenius K p e (f (g.val i j))
  simp only [iterateFrobenius_def, map_pow]

def fixedMap (r p e : ℕ) {F K : Type} [Field F] [Field K]
    [ExpChar F p] [ExpChar K p] (f : F →+* K) :
    SignedSU r p e F →* SignedSU r p e K where
  toFun g := ⟨Matrix.SpecialLinearGroup.map f g.val, by
    change graphFrobenius r p e K (Matrix.SpecialLinearGroup.map f g.val) =
      Matrix.SpecialLinearGroup.map f g.val
    rw [←map_graphFrobenius, mem_fixedSubgroup.mp g.property]⟩
  map_one' := Subtype.ext (map_one (Matrix.SpecialLinearGroup.map f))
  map_mul' g h := Subtype.ext (map_mul (Matrix.SpecialLinearGroup.map f) g.val h.val)

theorem fixedMap_injective (r p e : ℕ) {F K : Type} [Field F] [Field K]
    [ExpChar F p] [ExpChar K p] (f : F →+* K) (hf : Function.Injective f) :
    Function.Injective (fixedMap r p e f) := by
  intro g h he
  apply Subtype.ext
  apply mapSL_injective r f hf
  exact congrArg Subtype.val he

abbrev quadraticField (p e : ℕ) (L : Type) [Field L] [ExpChar L p] :=
  frobeniusFixedSubfield L p (2*e)

/-- Every fixed matrix descends entrywise to the actual q² fixed field. -/
theorem exists_quadratic_preimage (r p e : ℕ) (L : Type) [Field L] [ExpChar L p]
    (g : SignedSU r p e L) :
    ∃ x : SL r ↥(quadraticField p e L),
      Matrix.SpecialLinearGroup.map (quadraticField p e L).subtype x=(g : SL r L) := by
  let a := (fixedEquiv r p e L).symm g
  have ha : SlStd.specialLinearMulEquiv r (a : SlStd.points r L)=(g : SL r L) := by
    have hh := congrArg (fun z : SignedSU r p e L => (z : SL r L))
      ((fixedEquiv r p e L).apply_symm_apply g)
    change (fixedEquiv r p e L a : SL r L)=(g : SL r L) at hh
    rw [fixedEquiv_coe] at hh
    exact hh
  have hfixed : (a : SlStd.points r L) ∈
      fixedSubgroup (SlStd.frobenius r p (2*e) L) :=
    SlStd.fixedSubgroup_twistedFrobenius_le_fixedSubgroup_frobenius r p e L a.property
  obtain ⟨x,hx⟩ := SlStd.exists_mapGL_eq_of_mem_fixedSubgroup_frobenius
    r p (2*e) hfixed
  refine ⟨x,?_⟩
  apply Matrix.SpecialLinearGroup.toGL_injective
  calc
    Matrix.SpecialLinearGroup.toGL
        (Matrix.SpecialLinearGroup.map (quadraticField p e L).subtype x) =
        Matrix.SpecialLinearGroup.mapGL L x := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      rfl
    _ = (a : SlStd.points r L) := hx
    _ = Matrix.SpecialLinearGroup.toGL (g : SL r L) :=
      (SlStd.toGL_specialLinearMulEquiv r (a : SlStd.points r L)).symm.trans
        (congrArg Matrix.SpecialLinearGroup.toGL ha)

theorem quadratic_fixedMap_surjective (r p e : ℕ) (L : Type) [Field L] [ExpChar L p] :
    Function.Surjective (fixedMap r p e (quadraticField p e L).subtype) := by
  intro g
  obtain ⟨x,hx⟩ := exists_quadratic_preimage r p e L g
  have hfixed : graphFrobenius r p e ↥(quadraticField p e L) x=x := by
    apply mapSL_injective r (quadraticField p e L).subtype Subtype.val_injective
    rw [map_graphFrobenius, hx]
    exact mem_fixedSubgroup.mp g.property
  refine ⟨⟨x,hfixed⟩,?_⟩
  apply Subtype.ext
  exact hx

def quadraticFixedEquiv (r p e : ℕ) (L : Type) [Field L] [ExpChar L p] :
    SignedSU r p e ↥(quadraticField p e L) ≃* SignedSU r p e L :=
  MulEquiv.ofBijective (fixedMap r p e (quadraticField p e L).subtype)
    ⟨fixedMap_injective r p e _ Subtype.val_injective,
      quadratic_fixedMap_surjective r p e L⟩

/-- The exact classification recipe over the actual finite quadratic field.
The quotient is by the centre of the derived subgroup, not by an ambient
scalar group whose equality to that centre has not yet been established. -/
def candidateQuadraticEquiv (r p e : ℕ) (L : Type) [Field L] [ExpChar L p] :
    FixedPointCandidate (SlStd.twistedFrobenius r p e L) ≃*
      DerivedCentralQuotient (SignedSU r p e ↥(quadraticField p e L)) :=
  (candidateEquiv r p e L).trans
    (DerivedCentralQuotient.congr (quadraticFixedEquiv r p e L).symm)

variable {L : Type} [Field L] (p e : ℕ) [Fact p.Prime] [CharP L p]

theorem quadraticField_card [IsAlgClosed L] (he : 0<e) :
    Nat.card ↥(quadraticField p e L)=p^(2*e) :=
  FrobeniusFixedSubfieldGaloisEquivalence.card_eq p (2*e) (by omega)
    (quadraticField p e L) (fun _ => Iff.rfl)

theorem actual_fixed_finite (r : ℕ) (he : 0<e) :
    Finite ↥(fixedSubgroup (SlStd.twistedFrobenius r p e L)) := by
  letI : Finite ↥(quadraticField p e L) :=
    finite_frobeniusFixedSubfield L p (2*e) (by omega)
  letI : Finite (SignedSU r p e L) :=
    Finite.of_equiv (SignedSU r p e ↥(quadraticField p e L))
      (quadraticFixedEquiv r p e L).toEquiv
  exact Finite.of_equiv (SignedSU r p e L) (fixedEquiv r p e L).symm.toEquiv

theorem actual_candidate_finite (r : ℕ) (he : 0<e) :
    Finite (FixedPointCandidate (SlStd.twistedFrobenius r p e L)) := by
  letI := actual_fixed_finite (L := L) p e r he
  infer_instance

/-- Genuine finite-field data for the upstream unitary quantitative backend.
This supplies only its field record, not an unproved unitary-group equivalence. -/
def unitaryFieldData [IsAlgClosed L] (he : 0<e) :
    CFSG.LocalAnalysis.ComponentInitial.UnitaryFieldData p e ↥(quadraticField p e L) where
  prime := Fact.out
  one_le := by omega
  card := quadraticField_card p e he

/-- A genuine nonzero scalar for the Hermitian adjustment of the pinned
signed reversal in every rank, including characteristic two. -/
theorem exists_sign_scalar {K : Type} [Field K]
    (h : CFSG.LocalAnalysis.ComponentInitial.UnitaryFieldData p e K) (r : ℕ) :
    ∃ c : K,c≠0 ∧ h.bar c=(-1 : K)^r*c := by
  obtain ⟨a,ha⟩ := h.exists_bar_ne
  have hc : a-h.bar a≠0 := sub_ne_zero.mpr ha.symm
  have hb : h.bar (a-h.bar a)=-(a-h.bar a) := by
    rw [map_sub,h.bar_bar]
    ring
  refine ⟨(a-h.bar a)^r,pow_ne_zero _ hc,?_⟩
  rw [map_pow,hb,neg_eq_neg_one_mul,mul_pow]

/-- A direct quantitative consequence on the actual candidate, independent
of any SU recognition, actual simplicity, group order or generation premise. -/
theorem actual_candidate_card_le_matrix_space [IsAlgClosed L] (r : ℕ) (he : 0<e) :
    Nat.card (FixedPointCandidate (SlStd.twistedFrobenius r p e L)) ≤
      (p^(2*e))^((r+1)*(r+1)) := by
  let K := quadraticField p e L
  letI : Finite ↥K := finite_frobeniusFixedSubfield L p (2*e) (by omega)
  letI := actual_fixed_finite (L := L) p e r he
  have hmat : Nat.card (SignedSU r p e ↥K) ≤
      Nat.card (Matrix (Fin (r+1)) (Fin (r+1)) ↥K) := by
    apply Nat.card_le_card_of_injective (fun g : SignedSU r p e ↥K => g.val.val)
    intro g h hh
    apply Subtype.ext
    apply Subtype.ext
    exact hh
  have hfixed : Nat.card ↥(fixedSubgroup (SlStd.twistedFrobenius r p e L)) ≤
      (p^(2*e))^((r+1)*(r+1)) := by
    rw [Nat.card_congr ((fixedEquiv r p e L).trans
      (quadraticFixedEquiv r p e L).symm).toEquiv]
    change Nat.card (SignedSU r p e ↥K) ≤
      Nat.card (Fin (r+1) → Fin (r+1) → ↥K) at hmat
    simpa only [Nat.card_fun, Nat.card_fin, K, quadraticField_card p e he,
      ←pow_mul, Nat.mul_assoc] using hmat
  let D := ↥(commutator ↥(fixedSubgroup (SlStd.twistedFrobenius r p e L)))
  change Nat.card (D ⧸ Subgroup.center D) ≤ _
  calc
    Nat.card (D ⧸ Subgroup.center D) ≤ Nat.card D :=
      Nat.card_le_card_of_surjective (QuotientGroup.mk' (Subgroup.center D))
        (QuotientGroup.mk'_surjective _)
    _ ≤ Nat.card ↥(fixedSubgroup (SlStd.twistedFrobenius r p e L)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ ≤ (p^(2*e))^((r+1)*(r+1)) := hfixed

end SymmetricSubgroupAsymptotics.TauCetiUnitaryQuadraticDescent
