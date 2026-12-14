import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDOriginalDiagramCovariance
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Serre.CFSGSerreOrdinaryTwistModels
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Serre.CFSGSerreFixedModelEquivalence

/-! Transport of the literal historical twisted-D construction to fixed points
of the independent natural matrix field/fork automorphism. This does not identify
the latter with the actual SpinD-minus carrier. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGOrthogonalDOriginalTwistedFixedTransport
open CFSG.Models.Chevalley CFSGSerreModelRootGeneration CFSGSerreFixedModelEquivalence
open CFSGOrthogonalDOriginalProjectiveEquivalenceAllFields
open CFSGOrthogonalDOriginalFieldCovariance CFSGOrthogonalDOriginalDiagramCovariance
open CFSGOrthogonalDSerreMatrices CFSGSerreOrdinaryTwists
variable (s : ℕ) (q : CFSG.PrimePower)

/-- Coefficient Frobenius followed by the independent signed-coordinate fork. -/
def naturalAut : MulAut (elementaryProjective (q.Extension 2) (s+4)) :=
  (CFSGOrthogonalDElementaryFieldEquivalence.projectiveEquiv
    (definingFieldAutomorphism q 2) (s+4)).trans
    (projectiveForkAut (q.Extension 2) s)

theorem naturalAut_root (negative : Bool) (i : Fin (s+4)) (t : q.Extension 2) :
    naturalAut s q (matrixRoot (q.Extension 2) s negative i t) =
      matrixRoot (q.Extension 2) s negative (CFSG.Models.dTwist i) (t ^ q.order) := by
  change projectiveForkAut (q.Extension 2) s
    (CFSGOrthogonalDElementaryFieldEquivalence.projectiveEquiv
      (definingFieldAutomorphism q 2) (s+4)
      (matrixRoot (q.Extension 2) s negative i t)) = _
  rw [matrixFieldAut_root, projectiveForkAut_root, definingFieldAutomorphism_apply]

theorem sourceAut_root (negative : Bool) (i : Fin (s+4)) (t : q.Extension 2) :
    typeDModelAutomorphism (s+4) q (modelRoot (CartanMatrix.D (s+4))
      (q.Extension 2) negative i t) =
    modelRoot (CartanMatrix.D (s+4)) (q.Extension 2) negative
      (CFSG.Models.dTwist i) (t ^ q.order) := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  have h := CFSGSerreFieldDiagram.ambientAutomorphism_isRootElement
    (CartanMatrix.D (s+4)) (q.Extension 2) (CFSGSerreDiagram.dPermutation (s+4))
    (CFSGSerreDiagram.d_preserves (s+4)) (definingFieldAutomorphism q 2)
    negative i t (CFSGSerreLocalNilpotence.rootEquiv _ _ negative i t)
    (CFSGSerreLocalNilpotence.rootEquiv_isRootElement _ _ negative i t)
  exact h.trans (CFSGSerreLocalNilpotence.rootEquiv_isRootElement _ _ negative
    (CFSG.Models.dTwist i) (t ^ q.order)).symm

theorem sourceEquiv_twist (g : Model (CartanMatrix.D (s+4)) (q.Extension 2)) :
    naturalAut s q (sourceEquivElementaryProjective (q.Extension 2) s g) =
    sourceEquivElementaryProjective (q.Extension 2) s (typeDModelAutomorphism (s+4) q g) := by
  let e := sourceEquivElementaryProjective (q.Extension 2) s
  have he : (naturalAut s q).toMonoidHom.comp e.toMonoidHom =
      e.toMonoidHom.comp (typeDModelAutomorphism (s+4) q).toMonoidHom := by
    apply MonoidHom.eq_of_eqOn_dense (rootSet_generate (CartanMatrix.D (s+4)) (q.Extension 2))
    rintro _ ⟨negative,i,t,rfl⟩
    change naturalAut s q (sourceEquivElementaryProjective (q.Extension 2) s
      (modelRoot _ _ negative i t)) =
      sourceEquivElementaryProjective (q.Extension 2) s
        (typeDModelAutomorphism (s+4) q (modelRoot _ _ negative i t))
    rw [sourceAut_root, sourceEquiv_root, sourceEquiv_root, naturalAut_root]
  exact DFunLike.congr_fun he g

/-- The right-hand fixed group is defined by actual natural matrix operations. -/
def naturalFixed : Subgroup (elementaryProjective (q.Extension 2) (s+4)) where
  carrier := {g | naturalAut s q g = g}
  one_mem' := map_one _
  mul_mem' := by intro a b ha hb; exact (map_mul _ a b).trans (congrArg₂ (· * ·) ha hb)
  inv_mem' := by intro a ha; exact (map_inv _ a).trans (congrArg Inv.inv ha)

def fixedEquiv :
    fixedModel (CartanMatrix.D (s+4)) (q.Extension 2)
      (typeDModelAutomorphism (s+4) q).toMonoidHom ≃* naturalFixed s q where
  toFun g := ⟨sourceEquivElementaryProjective (q.Extension 2) s g.val, by
    change naturalAut s q _ = _
    have hg := g.property
    change typeDModelAutomorphism (s+4) q g.val = g.val at hg
    rw [sourceEquiv_twist, hg]⟩
  invFun g := ⟨(sourceEquivElementaryProjective (q.Extension 2) s).symm g.val, by
    change typeDModelAutomorphism (s+4) q
      ((sourceEquivElementaryProjective (q.Extension 2) s).symm g.val) =
      (sourceEquivElementaryProjective (q.Extension 2) s).symm g.val
    apply (sourceEquivElementaryProjective (q.Extension 2) s).injective
    rw [← sourceEquiv_twist, MulEquiv.apply_symm_apply]
    exact g.property⟩
  left_inv g := Subtype.ext ((sourceEquivElementaryProjective (q.Extension 2) s).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((sourceEquivElementaryProjective (q.Extension 2) s).apply_symm_apply g.val)
  map_mul' a b := Subtype.ext (map_mul _ a.val b.val)

/-- Exact historical lhs, transported through fixed, derived and full centre.
No Spin-minus recognition or fixed-quotient lifting assumption is supplied. -/
def oldTwistedDEquivNatural : CFSG.Models.TwistedD (s+4) q ≃*
    DerivedCentralQuotient (naturalFixed s q) :=
  (twistedFixedModelEquiv (CartanMatrix.D (s+4)) (q.Extension 2)
    CFSG.Models.dTwist (fun _ => q.order)
    (typeDModelAutomorphism (s+4) q).toMonoidHom (sourceAut_root s q)).trans
    (CFSGCenterQuotientEquiv.equiv (derivedEquiv (fixedEquiv s q)))

end SymmetricSubgroupAsymptotics.CFSGOrthogonalDOriginalTwistedFixedTransport
