import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDOriginalTwistedFixedTransport
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDNaturalStrictKernel
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGProjectiveFixedQuotient

/-! Exact historical twisted-D endpoint to projectively fixed natural carrier.
The two independently defined quotient automorphisms agree on every quotient
representative; no recognitional equality is supplied by a caller. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGOrthogonalDOriginalProjectiveFixed
open CFSGOrthogonalDSerreMatrices CFSGOrthogonalDOriginalTwistedFixedTransport
open CFSGOrthogonalDNaturalStrictKernel CFSGProjectiveFixedQuotient
variable (s : ℕ) (q : CFSG.PrimePower)

theorem quotientAut_eq_naturalAut :
    quotientAut (elementaryAut (q.Extension 2) s
      (CFSGSerreOrdinaryTwists.definingFieldAutomorphism q 2)) = naturalAut s q := by
  apply MulEquiv.ext
  intro z
  refine Quotient.inductionOn z ?_
  intro g
  rfl

def naturalFixedEquivClasses : naturalFixed s q ≃*
    fixedClasses (elementaryAut (q.Extension 2) s
      (CFSGSerreOrdinaryTwists.definingFieldAutomorphism q 2)) where
  toFun g := ⟨g.val, by
    change quotientAut _ g.val = g.val
    rw [quotientAut_eq_naturalAut s q]
    exact g.property⟩
  invFun g := ⟨g.val, by
    change naturalAut s q g.val = g.val
    rw [← quotientAut_eq_naturalAut s q]
    exact g.property⟩
  left_inv g := Subtype.ext rfl
  right_inv g := Subtype.ext rfl
  map_mul' a b := Subtype.ext rfl

/-- Exact historical lhs; this is the remaining classifier bridge source
carrier, expressed as the independent projective fixed-point quotient. -/
def oldTwistedDEquivProjectiveFixed : CFSG.Models.TwistedD (s+4) q ≃*
    CFSGSerreFixedModelEquivalence.DerivedCentralQuotient
      (fixedClasses (elementaryAut (q.Extension 2) s
        (CFSGSerreOrdinaryTwists.definingFieldAutomorphism q 2))) :=
  (oldTwistedDEquivNatural s q).trans (CFSGCenterQuotientEquiv.equiv
    (CFSGSerreFixedModelEquivalence.derivedEquiv (naturalFixedEquivClasses s q)))

end SymmetricSubgroupAsymptotics.CFSGOrthogonalDOriginalProjectiveFixed
