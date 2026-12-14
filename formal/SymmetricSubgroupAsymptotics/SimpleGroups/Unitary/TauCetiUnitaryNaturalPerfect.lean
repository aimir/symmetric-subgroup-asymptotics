import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.TauCetiUnitaryNaturalSignedComparison
import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.CFSGUnitarySignedHermitianNormalization
import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.TwistedA.CFSGTwistedAUnitaryCentralRootLabels
import CFSG.ClassicalGroups.UnitaryFlag.GramForm
import CFSG.LocalAnalysis.ComponentInitial.UnitaryPerfectFamily

/-! Perfectness of the literal old natural fixed group, by identifying its
matrix equations with the actual special-isometry group of a nondegenerate
Hermitian form. The scalar normalization works also in characteristic two.
No source simplicity, classification theorem or SU recognition is assumed. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiUnitaryNaturalPerfect
open Matrix CFSGTwistedANaturalMatrices CFSGTwistedAUpperUnipotent
open CFSGTwistedAUnitaryCoordinates CFSGTwistedAUnitaryParameters
open CFSGSerreOrdinaryTwists CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial CFSG.LinearGroups

def fieldData (q : CFSG.PrimePower) :
    UnitaryFieldData q.prime q.exponent (q.Extension 2) where
  prime := q.prime_isPrime
  one_le := q.exponent_pos
  card := GaloisField.card q.prime (2*q.exponent) (by have := q.exponent_pos; omega)

theorem bar_eq_sigma (q : CFSG.PrimePower) :
    (fieldData q).bar = (definingFieldAutomorphism q 2).toRingHom := by
  apply RingHom.ext
  intro x
  rw [UnitaryFieldData.bar_apply]
  change x ^ q.prime ^ q.exponent = definingFieldAutomorphism q 2 x
  rw [definingFieldAutomorphism_apply]
  rfl

theorem gramForm_eq_pair (q : CFSG.PrimePower) (r : ℕ)
    (C : Mat (q.Extension 2) r) (x y : Fin (r+1) → q.Extension 2) :
    gramForm (fieldData q) C x y =
      hermitianPair (definingFieldAutomorphism q 2) C x y := by
  rw [gramForm_apply, bar_eq_sigma]
  rfl

theorem scaled_mem_gramSU (q : CFSG.PrimePower) (r : ℕ)
    (c : q.Extension 2) (hc : c ≠ 0)
    (g : GeneralLinearGroup (Fin (r+1)) (q.Extension 2)) :
    g ∈ gramSU (fieldData q) (c • (signedReversalUnit (q.Extension 2) r : Mat _ r)) ↔
      g ∈ NaturalElementary (q.Extension 2) r ∧
        diagramFieldUnitHom (q.Extension 2) r
          (definingFieldAutomorphism q 2).toRingHom g = g := by
  rw [mem_gramSU, bar_eq_sigma]
  have hmap (M : Mat (q.Extension 2) r) :
      M.map (definingFieldAutomorphism q 2).toRingHom =
        M.map (definingFieldAutomorphism q 2) := by
    ext i j
    rfl
  constructor
  · rintro ⟨hform,hdet⟩
    refine ⟨unit_mem_natural_of_det _ _ g hdet,?_⟩
    apply unit_fixed_of_signedForm
    have hscaled : c • ((g.val.map (definingFieldAutomorphism q 2)).transpose *
        (signedReversalUnit (q.Extension 2) r : Mat _ r) * g.val) =
        c • (signedReversalUnit (q.Extension 2) r : Mat _ r) := by
      simpa only [mul_smul_comm, smul_mul_assoc, RingHom.mapMatrix_apply,
        hmap] using hform
    have hh := congrArg (fun M : Mat (q.Extension 2) r => c⁻¹ • M) hscaled
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul, RingHom.mapMatrix_apply,
      hmap] using hh
  · rintro ⟨hmem,hfixed⟩
    let k : naturalFixed r q := ⟨⟨g,hmem⟩,hfixed⟩
    refine ⟨?_,naturalElementary_det _ _ k.val⟩
    have hh := naturalFixed_signedForm q r k
    simpa only [mul_smul_comm, smul_mul_assoc, RingHom.mapMatrix_apply,
      hmap, k] using
      congrArg (fun M : Mat (q.Extension 2) r => c • M) hh

def naturalFixedEquivGramSU (q : CFSG.PrimePower) (r : ℕ)
    (c : q.Extension 2) (hc : c ≠ 0) :
    naturalFixed r q ≃*
      gramSU (fieldData q) (c • (signedReversalUnit (q.Extension 2) r : Mat _ r)) where
  toFun g := ⟨g.val.val, (scaled_mem_gramSU q r c hc _).mpr ⟨g.val.property,g.property⟩⟩
  invFun g := ⟨⟨g.val,((scaled_mem_gramSU q r c hc _).mp g.property).1⟩,
    ((scaled_mem_gramSU q r c hc _).mp g.property).2⟩
  left_inv g := rfl
  right_inv g := rfl
  map_mul' g h := rfl

def gramSUEquivSesq {p f : ℕ} {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    (h : UnitaryFieldData p f K) (C : Matrix I I K) :
    gramSU h C ≃* sesqSpecialUnitaryGroup (gramForm h C) := by
  let Ψ := Matrix.GeneralLinearGroup.toLin (n := I) (R := K)
  have hEq : (gramSU h C).map Ψ.toMonoidHom = sesqSpecialUnitaryGroup (gramForm h C) := by
    ext g
    constructor
    · rintro ⟨M,hM,rfl⟩
      exact (toLin_mem_sesqSpecialUnitaryGroup_iff h C M).mpr hM
    · intro hg
      exact ⟨Ψ.symm g,(toLin_mem_sesqSpecialUnitaryGroup_iff h C _).mp (by
        rwa [MulEquiv.apply_symm_apply]),Ψ.apply_symm_apply g⟩
  exact (Ψ.subgroupMap (gramSU h C)).trans (MulEquiv.subgroupCongr hEq)

/-- Keep the nondegeneracy calculation separate from the group equivalence
so elaboration never unfolds the whole normalized group frame. -/
theorem scaled_gramForm_separating (q : CFSG.PrimePower) (r : ℕ)
    (c : q.Extension 2) (hc : c ≠ 0) :
    (gramForm (fieldData q)
      (c • (signedReversalUnit (q.Extension 2) r : Mat _ r))).SeparatingLeft := by
  intro x hx
  by_contra hne
  obtain ⟨y,hy⟩ := hermitianPair_surjective (definingFieldAutomorphism q 2)
    (signedReversalUnit (q.Extension 2) r) x hne 1
  have hpair : gramForm (fieldData q)
      (c • (signedReversalUnit (q.Extension 2) r : Mat _ r)) x y =
      c * hermitianPair (definingFieldAutomorphism q 2)
        (signedReversalUnit (q.Extension 2) r : Mat _ r) x y := by
    rw [gramForm_eq_pair, CFSGHermitianMatrixPullback.scalar_form]
  have hh := hx y
  rw [hpair,hy,mul_one] at hh
  exact hc hh

theorem naturalFixed_perfect (q : CFSG.PrimePower) (r : ℕ)
    (hr : 2 ≤ r) (hexception : (r+1,q.order) ≠ (3,2)) :
    Group.IsPerfect (naturalFixed r q) := by
  classical
  obtain ⟨c,hc,hrec⟩ :=
    CFSGUnitarySignedHermitianNormalization.exists_scalar_reciprocal q r
  let C : Mat (q.Extension 2) r := c • (signedReversalUnit (q.Extension 2) r : Mat _ r)
  have hC : (C.map (fieldData q).bar).transpose = C := by
    ext i j
    have hh := hrec (Pi.single j 1) (Pi.single i 1)
    rw [CFSGHermitianMatrixPullback.basis_pair,
      CFSGHermitianMatrixPullback.basis_pair] at hh
    change (fieldData q).bar (C j i) = C i j
    rw [bar_eq_sigma]
    exact hh
  have hND : (gramForm (fieldData q) C).SeparatingLeft := by
    exact scaled_gramForm_separating q r c hc
  letI : Group.IsPerfect (sesqSpecialUnitaryGroup (gramForm (fieldData q) C)) :=
    unitary_perfect (fieldData q) (gramForm_isSymm _ hC) hND
      (by simpa only [Module.finrank_pi, Fintype.card_fin] using (show 3 ≤ r+1 by omega))
      (by simpa only [Module.finrank_pi, Fintype.card_fin, CFSG.PrimePower.order]
        using hexception)
  let e := (naturalFixedEquivGramSU q r c hc).trans (gramSUEquivSesq (fieldData q) C)
  exact Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective

end SymmetricSubgroupAsymptotics.TauCetiUnitaryNaturalPerfect
