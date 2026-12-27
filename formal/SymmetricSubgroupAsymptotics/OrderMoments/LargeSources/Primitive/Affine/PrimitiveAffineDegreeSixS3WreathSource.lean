
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineDegreeSixS3WreathSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.PrimitiveAffineDegreeSixNormalComparatorSource

/-!
# Weighted sources: `PrimitiveAffineDegreeSixS3WreathSource`

The weighted large residual sector needs the classification sources of `PrimitiveAffineDegreeSixS3WreathSource`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineDegreeSixS3WreathSource`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineDegreeSixS3WreathSource`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace DegreeSixS3Wreath
open _root_.SymmetricSubgroupAsymptotics.DegreeSixS3Wreath
end DegreeSixS3Wreath
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding DegreeSixNormalComparatorSource.source DegreeSixSelfComparatorSource.source PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7DegreeSixS3C2Source PreE7DegreeSixS3C2Source.source PreE7DegreeSixS3Source PreE7DegreeSixS3Source.source PreE7DegreeSixS3WreathSource PreE7DegreeSixS3WreathSource.source PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SelfComparatorSource PreE7SelfComparatorSource.toRankTailSourceOrYonedaTop PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PreE7UniformQuotientTailSourceData PreE7UniformQuotientTailSourceData.toRankTailSourceOrYonedaTop PrimitiveAffineDegreeSixOddIndexTailSource.source
/-- The old type `PreE7DegreeSixS3WreathSource`. Its weighted methods live in this namespace. -/
abbrev PreE7DegreeSixS3WreathSource := @_root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7DegreeSixS3WreathSource

namespace PreE7DegreeSixS3WreathSource
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7DegreeSixS3WreathSource hiding source
variable {U : PreE7NonPairActionClass 6}
  (S : PreE7DegreeSixS3WreathSource U)
  (A : DegreeSixS3Wreath.Algebra)
private theorem tailConstant_le :
    (S.model A).tailConstant ≤ (2 : ℝ) ^ (36 * (6 : ℝ)) := by
  change (Nat.card (DegreeSixS3Wreath.G ≃* DegreeSixS3Wreath.G) : ℝ) ≤ _
  calc
    (Nat.card (DegreeSixS3Wreath.G ≃* DegreeSixS3Wreath.G) : ℝ) ≤
        ((2 ^ 216 : ℕ) : ℝ) := by
      exact_mod_cast DegreeSixS3Wreath.automorphism_card_le
    _ = (2 : ℝ) ^ (36 * (6 : ℝ)) := by norm_num

/-- Completed degree-six source for the full wreath cell. -/
noncomputable def source : PreE7RankTailSourceOrYonedaTopData 6 U :=
  DegreeSixNormalComparatorSource.source (S.model A) (S.tailConstant_le A)

end PreE7DegreeSixS3WreathSource
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
