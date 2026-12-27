
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineTopTranslationSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.RelativeCompleteSourcePreE7Bridge
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.RelativeCompleteSourceEnvelope
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Wreath.ActualWreathCompressionTower

/-!
# Weighted sources: `PrimitiveAffineTopTranslationSource`

The weighted large residual sector needs the classification sources of `PrimitiveAffineTopTranslationSource`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineTopTranslationSource`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineTopTranslationSource`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PrimitiveAffineCyclicSource.toRankTailOwnerSource PrimitiveAffineDimensionOrderTailSource.toRankTailOwnerSource PrimitiveAffineImprimitiveBlockTransfer.ComponentSource PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData.source PrimitiveAffineImprimitiveBlockTransfer.degreeFiveFourTranslationSource PrimitiveAffineImprimitiveBlockTransfer.degreeThreeEightTranslationSource PrimitiveAffineImprimitiveBlockTransfer.topTranslationLayerSource PrimitiveAffineImprimitiveBlockTransfer.translationLayerSource PrimitiveAffineMediumOddSource.primitiveAffineMediumOdd_rankTailOwnerSourceData PrimitiveAffineMediumOddSource.source121 PrimitiveAffineMediumOddSource.source125 PrimitiveAffineMediumOddSource.source169 PrimitiveAffineMediumOddSource.source243 PrimitiveAffineMediumOddSource.source289 PrimitiveAffineOrderTailSource.toRankTailOwnerSource PrimitiveAffineSolubleSource.toRankTailOwnerSource RelativeCompleteSourceEnvelope.toRankTailSourceOrYonedaTopOfMargin preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop primitiveAffineEvenSoluble_rankTailOwnerSourceData
namespace PrimitiveAffineImprimitiveBlockTransfer
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer hiding ComponentSource PreE7PrimitiveAffineImprimitiveComponentSourceData PreE7PrimitiveAffineImprimitiveComponentSourceData.source degreeFiveFourTranslationSource degreeThreeEightTranslationSource topTranslationLayerSource translationLayerSource
variable {w : ℕ} {U : PreE7NonPairActionClass w}
  {basePoint : Fin w}
  (block : OriginalMinimalBlock
    (A := preE7NonPairAction w U) basePoint)
  (P : PrimitiveAffineProfile block.Component block.Fibre)
variable [Nontrivial block.Fibre]
/-- Construction-facing source obtained by stopping the affine transfer at
the literal block top. -/
noncomputable def topTranslationLayerSource
    (hlocal : ∀ q : LocalQuotient block P, q = 1)
    (H : ElementaryLayerJointCapacityBound
      (elementaryChart block P).p
      (QuotientGroup.mk' (E block P))
      (QuotientGroup.mk'_surjective (E block P))
      (elementaryChart block P).quotientRepresentation
      (elementaryChart block P).originalKernelChart)
    (hv : 2 ≤ Nat.card block.Points)
    (hm : preE7CharacterRho * w ≤
      ((evenWidth w : ℝ) - Nat.card block.Points) / 8 -
        Real.logb 2 (elementaryChart block P).p /
          (elementaryChart block P).p * H.capacity)
    (hD : ∀ b : ℕ, H.coefficient ≤
      (2 : ℝ) ^ (affineComponentWidthCost w +
        8 * (w : ℝ) * Real.logb 2 (b + 1))) :
    PreE7RankTailSourceOrYonedaTopData w U := by
  let T := topTranslationLayerEnvelope block P hlocal H
  apply RelativeCompleteSourceEnvelope.toRankTailSourceOrYonedaTopOfMargin
    .acert T
  refine
    { eta_nonneg := ?_
      seedDegree_two_le := ?_
      margin := ?_
      coefficient_bound := ?_ }
  · have hp1 : (1 : ℝ) ≤ (elementaryChart block P).p := by
      exact_mod_cast (elementaryChart block P).p_prime.one_le
    have hlog : 0 ≤ Real.logb 2 (elementaryChart block P).p :=
      Real.logb_nonneg (by norm_num) hp1
    have hp0 : (0 : ℝ) ≤ (elementaryChart block P).p := by positivity
    simpa only [T, topTranslationLayerEnvelope,
      RelativeCompleteSourceEnvelope.elementaryStep,
      RelativeCompleteSourceEnvelope.identity, add_zero] using!
      mul_nonneg (div_nonneg hlog hp0) H.capacity_nonneg
  · simpa only [T, topTranslationLayerEnvelope,
      RelativeCompleteSourceEnvelope.elementaryStep,
      RelativeCompleteSourceEnvelope.identity] using! hv
  · simpa only [T, topTranslationLayerEnvelope,
      RelativeCompleteSourceEnvelope.elementaryStep,
      RelativeCompleteSourceEnvelope.identity, add_zero] using! hm
  · intro b
    simpa only [T, topTranslationLayerEnvelope,
      RelativeCompleteSourceEnvelope.elementaryStep,
      RelativeCompleteSourceEnvelope.identity, mul_one] using! hD b

end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
