module

public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7PrimitiveBlockExhaustion
public import SymmetricSubgroupAsymptotics.Primitive.PrimitiveOuterOrderNumerics
public import SymmetricSubgroupAsymptotics.GroupTheory.SemisimpleOuterFactorPublished
public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7SmallWidthMenu

@[expose] public section

/-!
# Literal primitive classification and affine-consumer assembly

The primitive classification does not say that some arbitrarily supplied
semisimple profile exists.  It constructs the natural nonaffine socle profile,
or it constructs the regular normal prime-power subgroup of the affine case.
This file records that exact alternative for the original primitive action and
for the literal primitive component of an actual minimal block.

The published classification and the project-owned affine counting theorem
remain separate inputs.  Their assembler is the promised inhabitant of
`PreE7PrimitiveCatalogueExhaustionData`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics

/-- Concrete affine side of the primitive-socle dichotomy.  A normal
`p`-subgroup acts regularly on the primitive domain.  The elementary-abelian
conclusion follows from the standard primitive affine theorem and is not
needed by the assembly below, so the interface retains the smaller literal
witness used to select the already proved affine consumer. -/
structure PrimitiveAffineProfile
    (L Ω : Type*) [Group L] [MulAction L Ω] where
  p : ℕ
  p_prime : p.Prime
  V : Subgroup L
  [V_normal : V.Normal]
  V_pgroup : IsPGroup p V
  regular : ∀ x y : Ω, ∃! v : V, v • x = y

attribute [instance] PrimitiveAffineProfile.V_normal

namespace Non2UnipotentPrefixFiniteMenu

/-- Project-owned consumers for the affine side of the literal primitive
classification.  Each output is one of the concrete source/Yoneda objects
already integrated into the numerical recurrence. -/
structure PreE7PrimitiveAffineConsumerData where
  primitive : ∀ w (U : PreE7NonPairActionClass w), 5 ≤ w →
    MulAction.IsPreprimitive (preE7NonPairAction w U) (Fin w) →
    PrimitiveAffineProfile (preE7NonPairAction w U) (Fin w) →
    PreE7RankTailSourceOrYonedaTopData w U
  imprimitive : ∀ w (U : PreE7NonPairActionClass w), 5 ≤ w →
    (basePoint : Fin w) →
    (block : OriginalMinimalBlock
      (A := preE7NonPairAction w U) basePoint) →
    PrimitiveAffineProfile block.Component block.Fibre →
    PreE7RankTailSourceOrYonedaTopData w U

end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end
