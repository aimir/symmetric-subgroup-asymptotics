
import SymmetricSubgroupAsymptotics.Assembly.CFSGPrimitiveAffineOrderTraceSources
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.PrimitiveAffineNonsolubleSource

/-!
# Weighted sources: `CFSGPrimitiveAffineOrderTraceSources`

The weighted large residual sector needs the classification sources of `CFSGPrimitiveAffineOrderTraceSources`
with their per-source envelopes. This file repeats the declarations of `CFSGPrimitiveAffineOrderTraceSources`
that build those sources, over the weighted source types. Every other declaration is
used from `CFSGPrimitiveAffineOrderTraceSources`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.CFSGPrimitiveAffineOrderTraceSources
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding CFSGPrimitiveAffineOrderTraceSources.source128 CFSGPrimitiveAffineOrderTraceSources.source256 CFSGPrimitiveAffineOrderTraceSources.source49 PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PrimitiveAffineCyclicSource.toRankTailOwnerSource PrimitiveAffineDimensionOrderTailSource.toRankTailOwnerSource PrimitiveAffineMediumOddSource.primitiveAffineMediumOdd_rankTailOwnerSourceData PrimitiveAffineMediumOddSource.source121 PrimitiveAffineMediumOddSource.source125 PrimitiveAffineMediumOddSource.source169 PrimitiveAffineMediumOddSource.source243 PrimitiveAffineMediumOddSource.source289 PrimitiveAffineNonsolubleSource.rankTailOwnerSourceDataOfMargin PrimitiveAffineOrderTailSource.toRankTailOwnerSource PrimitiveAffineSolubleSource.toRankTailOwnerSource preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop primitiveAffineEvenSoluble_rankTailOwnerSourceData
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.CFSGPrimitiveAffineOrderTraceSources hiding source128 source256 source49
noncomputable def source49
    (U : PreE7NonPairActionClass 49)
    (hp : MulAction.IsPreprimitive (preE7NonPairAction 49 U) (Fin 49))
    (P : PrimitiveAffineProfile (preE7NonPairAction 49 U) (Fin 49))
    (hn : ¬ Group.IsSolvable (P.complement ⟨0,by decide⟩)) :
    PreE7RankTailOwnerSourceData 49 U := by
  let x : Fin 49 := ⟨0,by decide⟩
  let C := P.elementaryChart hp
  let T := FixedTargetCompositionTrace.canonical (P.complement x)
  exact PrimitiveAffineNonsolubleSource.rankTailOwnerSourceDataOfMargin
    (by decide) (by decide) hp P x C T hn
    (P.nonsoluble_margin_of_degree49_order hp x (by simp) T)

noncomputable def source128
    (U : PreE7NonPairActionClass 128)
    (hp : MulAction.IsPreprimitive (preE7NonPairAction 128 U) (Fin 128))
    (P : PrimitiveAffineProfile (preE7NonPairAction 128 U) (Fin 128))
    (hn : ¬ Group.IsSolvable (P.complement ⟨0,by decide⟩)) :
    PreE7RankTailOwnerSourceData 128 U := by
  let x : Fin 128 := ⟨0,by decide⟩
  let C := P.elementaryChart hp
  let T := FixedTargetCompositionTrace.canonical (P.complement x)
  exact PrimitiveAffineNonsolubleSource.rankTailOwnerSourceDataOfMargin
    (by decide) (by decide) hp P x C T hn
    (P.nonsoluble_margin_of_degree128_order hp x (by simp) T hn)

noncomputable def source256
    (U : PreE7NonPairActionClass 256)
    (hp : MulAction.IsPreprimitive (preE7NonPairAction 256 U) (Fin 256))
    (P : PrimitiveAffineProfile (preE7NonPairAction 256 U) (Fin 256))
    (hn : ¬ Group.IsSolvable (P.complement ⟨0,by decide⟩)) :
    PreE7RankTailOwnerSourceData 256 U := by
  let x : Fin 256 := ⟨0,by decide⟩
  let C := P.elementaryChart hp
  let T := FixedTargetCompositionTrace.canonical (P.complement x)
  exact PrimitiveAffineNonsolubleSource.rankTailOwnerSourceDataOfMargin
    (by decide) (by decide) hp P x C T hn
    (P.nonsoluble_margin_of_degree256_order hp x (by simp) T)

end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.CFSGPrimitiveAffineOrderTraceSources
