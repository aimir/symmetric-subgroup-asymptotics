import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineExceptionalKnownDegreeSources

/-!
# Final affine and T1 plumbing, parameterized only by the three active lanes

This module closes every assembly step after the degree-two, degree-three,
and degree-four residual source functions.  The final publication theorem
will instantiate those three arguments with their checked constructions;
no other project-owned input remains below this boundary.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu

open PrimitiveAffineImprimitiveBlockTransfer

abbrev PrimitiveAffineResidualDegreeSource (r : ℕ) :=
  ∀ {w : ℕ} (U : PreE7NonPairActionClass w) (_hw : 5 ≤ w)
    (basePoint : Fin w)
    (block : OriginalMinimalBlock
      (A := preE7NonPairAction w U) basePoint)
    (P : PrimitiveAffineProfile block.Component block.Fibre),
    ImprimitiveAffineResidualCapacityException
        (Nat.card block.Fibre) (Nat.card block.Points)
        (Nat.card block.Component) →
    Nat.card block.Fibre = r →
    PreE7RankTailSourceOrYonedaTopData w U

end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end
