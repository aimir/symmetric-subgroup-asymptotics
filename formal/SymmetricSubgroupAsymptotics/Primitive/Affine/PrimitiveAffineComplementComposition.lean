import SymmetricSubgroupAsymptotics.GroupTheory.FixedTargetCompositionTrace
import SymmetricSubgroupAsymptotics.Primitive.Affine.ChiefAbelianSeriesTransport
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineBottomFibre

/-!
# Composition budget of a primitive affine complement

The complement trace is pulled back to the literal quotient by the regular
translation subgroup, then prepended to that elementary subgroup.  The
published primitive composition-length theorem therefore bounds the exact
abelian exponent of the complement, with one additional saved edge when the
complement is nonsoluble.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical IsMulCommutative

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineProfile

variable {L Ω : Type} [Group L] [Finite L] [MulAction L Ω] [Finite Ω]
  [Nontrivial Ω] [FaithfulSMul L Ω]
  (P : PrimitiveAffineProfile L Ω)

/-- The quotient by translations is the actual point stabilizer. -/
def quotientComplementEquiv (x : Ω) :
    (L ⧸ P.V) ≃* P.complement x :=
  (QuotientGroup.quotientMulEquivOfEq
      (P.complementProjection_ker x).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (P.complementProjection x) (P.complementProjection_surjective x))

end PrimitiveAffineProfile
end SymmetricSubgroupAsymptotics

end
