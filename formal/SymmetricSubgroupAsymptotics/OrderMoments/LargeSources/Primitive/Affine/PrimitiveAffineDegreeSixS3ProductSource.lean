
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineDegreeSixS3ProductSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.PrimitiveAffineDegreeSixNormalComparatorSource

/-!
# Weighted sources: `PrimitiveAffineDegreeSixS3ProductSource`

The weighted large residual sector needs the classification sources of `PrimitiveAffineDegreeSixS3ProductSource`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineDegreeSixS3ProductSource`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineDegreeSixS3ProductSource`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace DegreeSixS3Product
open _root_.SymmetricSubgroupAsymptotics.DegreeSixS3Product
private abbrev S3 := Equiv.Perm (Fin 3)

end DegreeSixS3Product
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding DegreeSixNormalComparatorSource.source DegreeSixSelfComparatorSource.source PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7DegreeSixS3C2Source PreE7DegreeSixS3C2Source.source PreE7DegreeSixS3ProductSource PreE7DegreeSixS3ProductSource.source PreE7DegreeSixS3Source PreE7DegreeSixS3Source.source PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SelfComparatorSource PreE7SelfComparatorSource.toRankTailSourceOrYonedaTop PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PreE7UniformQuotientTailSourceData PreE7UniformQuotientTailSourceData.toRankTailSourceOrYonedaTop PrimitiveAffineDegreeSixOddIndexTailSource.source
/-- The old type `PreE7DegreeSixS3ProductSource`. Its weighted methods live in this namespace. -/
abbrev PreE7DegreeSixS3ProductSource := @_root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7DegreeSixS3ProductSource

namespace PreE7DegreeSixS3ProductSource
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7DegreeSixS3ProductSource hiding source
variable {U : PreE7NonPairActionClass 6}
  (S : PreE7DegreeSixS3ProductSource U)
  (A : DegreeSixS3Product.Algebra)
private theorem tailConstant_le :
    (S.model A).tailConstant ≤ (2 : ℝ) ^ (36 * (6 : ℝ)) := by
  change (Nat.card (DegreeSixS3Product.G ≃* DegreeSixS3Product.G) : ℝ) ≤ _
  calc
    (Nat.card (DegreeSixS3Product.G ≃* DegreeSixS3Product.G) : ℝ) ≤
        ((2 ^ 216 : ℕ) : ℝ) := by
      exact_mod_cast DegreeSixS3Product.automorphism_card_le
    _ = (2 : ℝ) ^ (36 * (6 : ℝ)) := by norm_num

/-- Completed degree-six source, ready for the exceptional-cell dispatcher
once the literal action has been classified as `S₃ × S₃`. -/
noncomputable def source : PreE7RankTailSourceOrYonedaTopData 6 U :=
  DegreeSixNormalComparatorSource.source (S.model A) (S.tailConstant_le A)

end PreE7DegreeSixS3ProductSource
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
