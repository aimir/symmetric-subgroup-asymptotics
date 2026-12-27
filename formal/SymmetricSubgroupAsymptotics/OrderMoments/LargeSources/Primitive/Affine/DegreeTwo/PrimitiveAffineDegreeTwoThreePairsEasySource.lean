module

public import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoThreePairsEasySource
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7AbstractS4Source
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7SelfComparatorSource
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.PrimitiveAffineDegreeSixSmallComparators

@[expose] public section

/-!
# Weighted sources: `PrimitiveAffineDegreeTwoThreePairsEasySource`

The weighted large residual sector needs the classification sources of `PrimitiveAffineDegreeTwoThreePairsEasySource`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineDegreeTwoThreePairsEasySource`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineDegreeTwoThreePairsEasySource`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding DegreeSixSelfComparatorSource.source PreE7AbstractS4Source PreE7AbstractS4Source.toRankTailOwnerSource PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7DegreeSixS3C2Source PreE7DegreeSixS3C2Source.source PreE7DegreeSixS3Source PreE7DegreeSixS3Source.source PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SelfComparatorSource PreE7SelfComparatorSource.toRankTailSourceOrYonedaTop PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PreE7UniformQuotientTailSourceData PreE7UniformQuotientTailSourceData.toRankTailSourceOrYonedaTop PrimitiveAffineDegreeSixOddIndexTailSource.source PublishedThreePairEasyModel PublishedThreePairEasyModel.source
/-- The old type `PublishedThreePairEasyModel`. Its weighted methods live in this namespace. -/
abbrev PublishedThreePairEasyModel := @_root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PublishedThreePairEasyModel

namespace PublishedThreePairEasyModel
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PublishedThreePairEasyModel hiding source
/-- Every easy row enters the exact source-or-Yoneda-top interface. -/
noncomputable def source
    {U : PreE7NonPairActionClass 6}
    (M : PublishedThreePairEasyModel U) :
    PreE7RankTailSourceOrYonedaTopData 6 U :=
  match M with
  | .cyclicSix e =>
      DegreeSixSelfComparatorSource.source U 5 (by norm_num) (by norm_num)
        (cyclicSixComparatorAction.comp e.toMonoidHom)
        (cyclicSixComparatorAction_injective.comp e.injective)
  | .alternatingFour e =>
      DegreeSixSelfComparatorSource.source U 4 (by norm_num) (by norm_num)
        (ThreePairEasyA4.subtype.comp e.toMonoidHom)
        (Subtype.val_injective.comp e.injective)
  | .symmetricThree e =>
      _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7DegreeSixS3Source.source (S := PreE7DegreeSixS3Source.mk e)
  | .symmetricThreeTimesTwo e =>
      _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7DegreeSixS3C2Source.source (S := PreE7DegreeSixS3C2Source.mk e)
  | .abstractSymmetricFour e =>
      .inl ((_root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7AbstractS4Source.toRankTailOwnerSource (S := (PreE7AbstractS4Source.mk e))))

end PublishedThreePairEasyModel
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
