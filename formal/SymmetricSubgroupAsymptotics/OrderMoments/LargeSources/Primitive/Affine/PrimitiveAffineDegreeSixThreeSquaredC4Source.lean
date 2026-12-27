
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineDegreeSixThreeSquaredC4Source
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.PrimitiveAffineDegreeSixNormalComparatorSource

/-!
# Weighted sources: `PrimitiveAffineDegreeSixThreeSquaredC4Source`

The weighted large residual sector needs the classification sources of `PrimitiveAffineDegreeSixThreeSquaredC4Source`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineDegreeSixThreeSquaredC4Source`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineDegreeSixThreeSquaredC4Source`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace DegreeSixThreeSquaredC4
open _root_.SymmetricSubgroupAsymptotics.DegreeSixThreeSquaredC4
end DegreeSixThreeSquaredC4
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding DegreeSixNormalComparatorSource.source DegreeSixSelfComparatorSource.source PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7DegreeSixS3C2Source PreE7DegreeSixS3C2Source.source PreE7DegreeSixS3Source PreE7DegreeSixS3Source.source PreE7DegreeSixThreeSquaredC4Source PreE7DegreeSixThreeSquaredC4Source.source PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SelfComparatorSource PreE7SelfComparatorSource.toRankTailSourceOrYonedaTop PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PreE7UniformQuotientTailSourceData PreE7UniformQuotientTailSourceData.toRankTailSourceOrYonedaTop PrimitiveAffineDegreeSixOddIndexTailSource.source
/-- The old type `PreE7DegreeSixThreeSquaredC4Source`. Its weighted methods live in this namespace. -/
abbrev PreE7DegreeSixThreeSquaredC4Source := @_root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7DegreeSixThreeSquaredC4Source

namespace PreE7DegreeSixThreeSquaredC4Source
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7DegreeSixThreeSquaredC4Source hiding source
variable {U : PreE7NonPairActionClass 6}
  (S : PreE7DegreeSixThreeSquaredC4Source U)
private theorem tailConstant_le :
    S.model.tailConstant ≤ (2 : ℝ) ^ (36 * (6 : ℝ)) := by
  change (Nat.card (AffineModel.Aff S.R ≃* AffineModel.Aff S.R) : ℝ) ≤ _
  calc
    (Nat.card (AffineModel.Aff S.R ≃* AffineModel.Aff S.R) : ℝ) ≤
        ((2 ^ 216 : ℕ) : ℝ) := by
      exact_mod_cast S.automorphism_card_le
    _ = (2 : ℝ) ^ (36 * (6 : ℝ)) := by norm_num

/-- Completed degree-six source for the irreducible `3² : C₄` cell. -/
noncomputable def source : PreE7RankTailSourceOrYonedaTopData 6 U :=
  DegreeSixNormalComparatorSource.source S.model S.tailConstant_le

end PreE7DegreeSixThreeSquaredC4Source
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
