import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.TauCetiTypeAGraphConjugatorEntries
import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.TauCetiUnitaryQuadraticDescent
import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.TwistedA.CFSGTwistedANaturalSignedForm
import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.TwistedA.CFSGTwistedANaturalSL
import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.TwistedA.CFSGTwistedAUpperUnipotent

/-! The pinned TauCeti and existing natural-unitary groups use the SAME
signed reversal and the SAME defining field power. No change of Gram basis,
old-model simplicity, source recognition or quantitative hypothesis is used. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiUnitaryNaturalSignedComparison
open TauCeti TauCetiUnitarySignedFixedCandidate TauCetiUnitaryQuadraticDescent
open CFSGTwistedANaturalMatrices CFSGTwistedAUpperUnipotent

theorem conjugator_eq_signedReversal (r : ℕ) (F : Type) [Field F] :
    typeAGraphConjugator r F=signedReversalUnit F r := by
  apply Units.ext
  ext i j
  rw [TauCetiTypeAGraphConjugatorEntries.conjugator_apply, signedReversalUnit_apply]
  rfl

theorem inverseTranspose_eq (r : ℕ) (F : Type) [Field F]
    (u : (CFSGTwistedANaturalMatrices.Mat F r)ˣ) :
    inverseTransposeUnit F r u=Matrix.GeneralLinearGroup.inverseTranspose u := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.coe_inverseTranspose]
  rfl

theorem diagram_eq_graph (r : ℕ) (F : Type) [Field F]
    (u : (CFSGTwistedANaturalMatrices.Mat F r)ˣ) :
    diagramUnitHom F r u=typeAGraphAutomorphism r F u := by
  change signedReversalUnit F r * inverseTransposeUnit F r u *
    (signedReversalUnit F r)⁻¹=typeAGraphAutomorphism r F u
  rw [typeAGraphAutomorphism_apply, conjugator_eq_signedReversal, inverseTranspose_eq]

theorem fieldHom_eq (q : CFSG.PrimePower) :
    (CFSGSerreOrdinaryTwists.definingFieldAutomorphism q 2).toRingHom =
      iterateFrobenius (q.Extension 2) q.prime q.exponent := by
  apply RingHom.ext
  intro x
  change CFSGSerreOrdinaryTwists.definingFieldAutomorphism q 2 x =
    iterateFrobenius (q.Extension 2) q.prime q.exponent x
  rw [CFSGSerreOrdinaryTwists.definingFieldAutomorphism_apply, iterateFrobenius_def]
  rfl

theorem diagramField_eq (r : ℕ) (q : CFSG.PrimePower)
    (u : (CFSGTwistedANaturalMatrices.Mat (q.Extension 2) r)ˣ) :
    diagramFieldUnitHom (q.Extension 2) r
        (CFSGSerreOrdinaryTwists.definingFieldAutomorphism q 2).toRingHom u =
      typeAGraphAutomorphism r (q.Extension 2)
        (Matrix.GeneralLinearGroup.map
          (iterateFrobenius (q.Extension 2) q.prime q.exponent) u) := by
  change diagramUnitHom (q.Extension 2) r
    (Matrix.GeneralLinearGroup.map
      (CFSGSerreOrdinaryTwists.definingFieldAutomorphism q 2).toRingHom u)=_
  rw [diagram_eq_graph,fieldHom_eq]

theorem natural_toGL (r : ℕ) (F : Type) [Field F]
    (u : NaturalElementary F r) :
    Matrix.SpecialLinearGroup.toGL (naturalSpecialLinearEquiv F r u)=u.val := by
  apply Units.ext
  rfl

theorem natural_fixed_iff (r : ℕ) (q : CFSG.PrimePower)
    (u : NaturalElementary (q.Extension 2) r) :
    u ∈ naturalFixed r q ↔
      graphFrobenius r q.prime q.exponent (q.Extension 2)
        (naturalSpecialLinearEquiv (q.Extension 2) r u)=
        naturalSpecialLinearEquiv (q.Extension 2) r u := by
  change diagramFieldUnitHom (q.Extension 2) r
    (CFSGSerreOrdinaryTwists.definingFieldAutomorphism q 2).toRingHom u.val=u.val ↔ _
  rw [diagramField_eq]
  constructor
  · intro h
    apply Matrix.SpecialLinearGroup.toGL_injective
    simpa only [graphFrobenius_apply, Matrix.SpecialLinearGroup.toGL_typeAGraphAutomorphism,
      toGL_map, natural_toGL] using h
  · intro h
    have hh := congrArg Matrix.SpecialLinearGroup.toGL h
    simpa only [graphFrobenius_apply, Matrix.SpecialLinearGroup.toGL_typeAGraphAutomorphism,
      toGL_map, natural_toGL] using hh

def naturalFixedEquivSignedSU (r : ℕ) (q : CFSG.PrimePower) :
    naturalFixed r q ≃* SignedSU r q.prime q.exponent (q.Extension 2) where
  toFun u := ⟨naturalSpecialLinearEquiv (q.Extension 2) r u.val,
    (natural_fixed_iff r q u.val).mp u.property⟩
  invFun g := ⟨(naturalSpecialLinearEquiv (q.Extension 2) r).symm g.val,
    (natural_fixed_iff r q _).mpr (by
      simpa only [MulEquiv.apply_symm_apply] using mem_fixedSubgroup.mp g.property)⟩
  left_inv u := Subtype.ext ((naturalSpecialLinearEquiv (q.Extension 2) r).symm_apply_apply u.val)
  right_inv g := Subtype.ext ((naturalSpecialLinearEquiv (q.Extension 2) r).apply_symm_apply g.val)
  map_mul' u v := Subtype.ext ((naturalSpecialLinearEquiv (q.Extension 2) r).map_mul u.val v.val)

end SymmetricSubgroupAsymptotics.TauCetiUnitaryNaturalSignedComparison
