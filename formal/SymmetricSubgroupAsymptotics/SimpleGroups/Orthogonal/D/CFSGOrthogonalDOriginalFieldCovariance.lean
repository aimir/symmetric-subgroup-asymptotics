import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDOriginalProjectiveEquivalenceAllFields
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDElementaryFieldEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Serre.CFSGSerreFieldDiagram

/-! Literal signed-root and coefficient-field covariance of the proved
original D matrix equivalence. This is a prerequisite for twisted-D and
D4-triality comparisons, not a fixed-subgroup recognition theorem. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGOrthogonalDOriginalFieldCovariance
open CFSG.Models.Chevalley CFSGSerreModelRootGeneration
open CFSGOrthogonalDSerreMatrices
open CFSGOrthogonalDOriginalProjectiveEquivalenceAllFields

variable (K : Type) [Field K] (s : ℕ)

def matrixRoot (negative : Bool) (i : Fin (s+4)) (t : K) : elementaryProjective K (s+4) :=
  QuotientGroup.mk' (Subgroup.center (elementaryRootGroup K (s+4)))
    (CFSGOrthogonalDBinaryElements.rootElement K (s+4) negative i t)

private theorem action_mk (g : elementaryRootGroup K (s+4)) :
    elementaryProjectiveActionEquiv K s
      (QuotientGroup.mk' (Subgroup.center (elementaryRootGroup K (s+4))) g) =
      (elementaryImageAction K (s+4) (by omega)).rangeRestrict g := by
  rfl

/-- Both signed simple-root families retain their literal parameters. -/
theorem sourceEquiv_root (negative : Bool) (i : Fin (s+4)) (t : K) :
    sourceEquivElementaryProjective K s (modelRoot (CartanMatrix.D (s+4)) K negative i t) =
      matrixRoot K s negative i t := by
  apply (elementaryProjectiveActionEquiv K s).injective
  change elementaryProjectiveActionEquiv K s
      ((elementaryProjectiveActionEquiv K s).symm
        (sourceActionIntoElementaryRange K (s+4) (by omega)
          (modelRoot (CartanMatrix.D (s+4)) K negative i t))) = _
  rw [MulEquiv.apply_symm_apply, matrixRoot, action_mk]
  apply Subtype.ext
  change orthogonalImageRepresentation K (s+4) (by omega)
      (modelRoot (CartanMatrix.D (s+4)) K negative i t) =
    elementaryImageAction K (s+4) (by omega) (CFSGOrthogonalDBinaryElements.rootElement K (s+4) negative i t)
  exact CFSGSerreSquareZeroMatrix.source_root_action_eq_elementary
    (realizationData (s+4) (by omega)) K (rootTransvection K (s+4))
    (rootTransvection_val_data K (s+4) (by omega))
    (rootTransvection_inv_val_data K (s+4) (by omega)) negative i t

def sourceFieldAut (sigma : K ≃+* K) : MulAut (Model (CartanMatrix.D (s+4)) K) :=
  CFSGSerreFieldDiagram.modelAutomorphism (CartanMatrix.D (s+4)) K
    (Equiv.refl _) (fun _ _ => rfl) sigma

theorem sourceFieldAut_root (sigma : K ≃+* K) (negative : Bool)
    (i : Fin (s+4)) (t : K) :
    sourceFieldAut K s sigma (modelRoot (CartanMatrix.D (s+4)) K negative i t) =
      modelRoot (CartanMatrix.D (s+4)) K negative i (sigma t) := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  have h := CFSGSerreFieldDiagram.ambientAutomorphism_isRootElement
    (CartanMatrix.D (s+4)) K (Equiv.refl _) (fun _ _ => rfl) sigma negative i t
    (CFSGSerreLocalNilpotence.rootEquiv (CartanMatrix.D (s+4)) K negative i t)
    (CFSGSerreLocalNilpotence.rootEquiv_isRootElement (CartanMatrix.D (s+4)) K negative i t)
  exact h.trans (CFSGSerreLocalNilpotence.rootEquiv_isRootElement
    (CartanMatrix.D (s+4)) K negative i (sigma t)).symm

/-- Target automorphism is the actual matrix coefficient map, then the
full-centre quotient functor. It is not defined by transporting sourceFieldAut. -/
theorem matrixFieldAut_root (sigma : K ≃+* K) (negative : Bool)
    (i : Fin (s+4)) (t : K) :
    CFSGOrthogonalDElementaryFieldEquivalence.projectiveEquiv sigma (s+4)
      (matrixRoot K s negative i t) = matrixRoot K s negative i (sigma t) := by
  change QuotientGroup.mk' (Subgroup.center (elementaryRootGroup K (s+4)))
      (CFSGOrthogonalDMatrixScalarExtension.scalarElementaryHom sigma.toRingHom (s+4)
        (CFSGOrthogonalDBinaryElements.rootElement K (s+4) negative i t)) = _
  rw [CFSGOrthogonalDMatrixScalarExtension.scalarElementaryHom_root]
  rfl

/-- Actual field covariance on the entire original group follows from
literal signed-root identities and the original root generation theorem. -/
theorem sourceEquiv_field (sigma : K ≃+* K) (g : Model (CartanMatrix.D (s+4)) K) :
    CFSGOrthogonalDElementaryFieldEquivalence.projectiveEquiv sigma (s+4)
      (sourceEquivElementaryProjective K s g) =
    sourceEquivElementaryProjective K s (sourceFieldAut K s sigma g) := by
  let f := (CFSGOrthogonalDElementaryFieldEquivalence.projectiveEquiv sigma (s+4)).toMonoidHom.comp
    (sourceEquivElementaryProjective K s).toMonoidHom
  let h := (sourceEquivElementaryProjective K s).toMonoidHom.comp
    (sourceFieldAut K s sigma).toMonoidHom
  have he : f = h := by
    apply MonoidHom.eq_of_eqOn_dense (rootSet_generate (CartanMatrix.D (s+4)) K)
    rintro _ ⟨negative,i,t,rfl⟩
    change CFSGOrthogonalDElementaryFieldEquivalence.projectiveEquiv sigma (s+4)
        (sourceEquivElementaryProjective K s (modelRoot _ K negative i t)) =
      sourceEquivElementaryProjective K s (sourceFieldAut K s sigma (modelRoot _ K negative i t))
    rw [sourceFieldAut_root, sourceEquiv_root, sourceEquiv_root, matrixFieldAut_root]
  exact DFunLike.congr_fun he g

end SymmetricSubgroupAsymptotics.CFSGOrthogonalDOriginalFieldCovariance
