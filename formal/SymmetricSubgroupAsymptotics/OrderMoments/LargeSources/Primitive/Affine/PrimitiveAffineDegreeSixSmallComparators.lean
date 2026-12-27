module

public import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineDegreeSixSmallComparators
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7SelfComparatorSource

@[expose] public section

/-!
# Weighted sources: `PrimitiveAffineDegreeSixSmallComparators`

The weighted large residual sector needs the classification sources of `PrimitiveAffineDegreeSixSmallComparators`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineDegreeSixSmallComparators`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineDegreeSixSmallComparators`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding DegreeSixSelfComparatorSource.source PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7DegreeSixS3C2Source PreE7DegreeSixS3C2Source.source PreE7DegreeSixS3Source PreE7DegreeSixS3Source.source PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SelfComparatorSource PreE7SelfComparatorSource.toRankTailSourceOrYonedaTop PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PreE7UniformQuotientTailSourceData PreE7UniformQuotientTailSourceData.toRankTailSourceOrYonedaTop PrimitiveAffineDegreeSixOddIndexTailSource.source
/-- The old type `PreE7DegreeSixS3Source`. Its weighted methods live in this namespace. -/
abbrev PreE7DegreeSixS3Source := @_root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7DegreeSixS3Source

namespace PreE7DegreeSixS3Source
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7DegreeSixS3Source hiding source
variable {U : PreE7NonPairActionClass 6} (S : PreE7DegreeSixS3Source U)
/-- The natural three-point action gives the completed ambient source. -/
noncomputable def source : PreE7RankTailSourceOrYonedaTopData 6 U :=
  DegreeSixSelfComparatorSource.source U 3 (by norm_num) (by norm_num)
    S.equiv.toMonoidHom S.equiv.injective

end PreE7DegreeSixS3Source
/-- The old type `PreE7DegreeSixS3C2Source`. Its weighted methods live in this namespace. -/
abbrev PreE7DegreeSixS3C2Source := @_root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7DegreeSixS3C2Source

namespace PreE7DegreeSixS3C2Source
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7DegreeSixS3C2Source hiding source
variable {U : PreE7NonPairActionClass 6} (S : PreE7DegreeSixS3C2Source U)
/-- The disjoint five-point action gives the completed ambient source. -/
noncomputable def source : PreE7RankTailSourceOrYonedaTopData 6 U :=
  DegreeSixSelfComparatorSource.source U 5 (by norm_num) (by norm_num)
    (s3c2Action.comp S.equiv.toMonoidHom)
    (s3c2Action_injective.comp S.equiv.injective)

end PreE7DegreeSixS3C2Source
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
