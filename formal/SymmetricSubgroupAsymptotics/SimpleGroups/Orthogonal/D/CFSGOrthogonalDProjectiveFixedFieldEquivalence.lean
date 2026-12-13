import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDNaturalStrictKernel
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGProjectiveFixedQuotient
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Serre.CFSGSerreFixedModelEquivalence

/-! Actual coefficient-field equivalences transport the independent
projectively fixed natural carrier. The only covariance datum concerns
field automorphisms; same-omega normalization proves it explicitly. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGOrthogonalDProjectiveFixedFieldEquivalence
open CFSGOrthogonalDSerreMatrices CFSGOrthogonalDNaturalStrictKernel CFSGProjectiveFixedQuotient
open CFSGOrthogonalDElementaryFieldEquivalence CFSGOrthogonalDMatrixScalarExtension
variable {F K : Type} [Field F] [Field K] [Finite F] [Finite K]
    (s : ℕ) (e : F ≃+* K) (a : F ≃+* F) (b : K ≃+* K)
    (hab : ∀ x, e (a x) = b (e x))

include hab in
theorem elementary_covariance (g : elementaryRootGroup F (s+4)) :
    elementaryEquiv e (s+4) (elementaryAut F s a g) =
      elementaryAut K s b (elementaryEquiv e (s+4) g) := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  change e (a ((g.val : Mat F (s+4))
    (CFSGOrthogonalDForkMatrixCovariance.fork (s+4) (by omega) i)
    (CFSGOrthogonalDForkMatrixCovariance.fork (s+4) (by omega) j))) =
    b (e ((g.val : Mat F (s+4))
      (CFSGOrthogonalDForkMatrixCovariance.fork (s+4) (by omega) i)
      (CFSGOrthogonalDForkMatrixCovariance.fork (s+4) (by omega) j)))
  exact hab _

include hab in
theorem projective_covariance (g : elementaryProjective F (s+4)) :
    projectiveEquiv e (s+4) (quotientAut (elementaryAut F s a) g) =
      quotientAut (elementaryAut K s b) (projectiveEquiv e (s+4) g) := by
  refine Quotient.inductionOn g ?_
  intro x
  change (QuotientGroup.mk' (Subgroup.center (elementaryRootGroup K (s+4))))
    (elementaryEquiv e (s+4) (elementaryAut F s a x)) =
    (QuotientGroup.mk' (Subgroup.center (elementaryRootGroup K (s+4))))
      (elementaryAut K s b (elementaryEquiv e (s+4) x))
  rw [elementary_covariance s e a b hab]

def fixedEquiv : fixedClasses (elementaryAut F s a) ≃* fixedClasses (elementaryAut K s b) where
  toFun g := ⟨projectiveEquiv e (s+4) g.val, by
    have hg : quotientAut (elementaryAut F s a)
        (g.val : elementaryProjective F (s+4)) = g.val := g.property
    exact (projective_covariance s e a b hab
      (g.val : elementaryProjective F (s+4))).symm.trans
        (congrArg (projectiveEquiv e (s+4)) hg)⟩
  invFun g := ⟨(projectiveEquiv e (s+4)).symm g.val, by
    apply (projectiveEquiv e (s+4)).injective
    have hx := (projectiveEquiv e (s+4)).apply_symm_apply
      (g.val : elementaryProjective K (s+4))
    have hg : quotientAut (elementaryAut K s b)
        (g.val : elementaryProjective K (s+4)) = g.val := g.property
    exact (projective_covariance s e a b hab
      ((projectiveEquiv e (s+4)).symm (g.val : elementaryProjective K (s+4)))).trans
        ((congrArg (quotientAut (elementaryAut K s b)) hx).trans (hg.trans hx.symm))⟩
  left_inv g := Subtype.ext ((projectiveEquiv e (s+4)).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((projectiveEquiv e (s+4)).apply_symm_apply g.val)
  map_mul' x y := Subtype.ext (map_mul _ x.val y.val)

def derivedCentralEquiv :
    CFSGSerreFixedModelEquivalence.DerivedCentralQuotient (fixedClasses (elementaryAut F s a)) ≃*
    CFSGSerreFixedModelEquivalence.DerivedCentralQuotient (fixedClasses (elementaryAut K s b)) :=
  CFSGCenterQuotientEquiv.equiv (CFSGSerreFixedModelEquivalence.derivedEquiv
    (fixedEquiv s e a b hab))

end SymmetricSubgroupAsymptotics.CFSGOrthogonalDProjectiveFixedFieldEquivalence
