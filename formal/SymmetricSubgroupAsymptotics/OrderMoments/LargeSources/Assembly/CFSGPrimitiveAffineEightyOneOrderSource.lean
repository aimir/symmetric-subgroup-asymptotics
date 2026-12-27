
import SymmetricSubgroupAsymptotics.Assembly.CFSGPrimitiveAffineEightyOneOrderSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Assembly.CFSGPrimitiveAffineFullTraceSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure

/-!
# Weighted sources: `CFSGPrimitiveAffineEightyOneOrderSource`

The weighted large residual sector needs the classification sources of `CFSGPrimitiveAffineEightyOneOrderSource`
with their per-source envelopes. This file repeats the declarations of `CFSGPrimitiveAffineEightyOneOrderSource`
that build those sources, over the weighted source types. Every other declaration is
used from `CFSGPrimitiveAffineEightyOneOrderSource`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding CFSGPrimitiveAffineEightyOneOrderSource.source CFSGPrimitiveAffineFullTraceSource.rankTailOwnerSourceDataOfMargin PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PrimitiveAffineCyclicSource.toRankTailOwnerSource PrimitiveAffineDimensionOrderTailSource.toRankTailOwnerSource PrimitiveAffineMediumOddSource.primitiveAffineMediumOdd_rankTailOwnerSourceData PrimitiveAffineMediumOddSource.source121 PrimitiveAffineMediumOddSource.source125 PrimitiveAffineMediumOddSource.source169 PrimitiveAffineMediumOddSource.source243 PrimitiveAffineMediumOddSource.source289 PrimitiveAffineOrderTailSource.toRankTailOwnerSource PrimitiveAffineSolubleSource.toRankTailOwnerSource preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop primitiveAffineEvenSoluble_rankTailOwnerSourceData
namespace CFSGPrimitiveAffineEightyOneOrderSource
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.CFSGPrimitiveAffineEightyOneOrderSource hiding source
open _root_.SymmetricSubgroupAsymptotics.PrimitiveAffineProfile
private theorem exponent_margin
    (U : PreE7NonPairActionClass 81)
    (P : PrimitiveAffineProfile (preE7NonPairAction 81 U) (Fin 81))
    (hp : MulAction.IsPreprimitive (preE7NonPairAction 81 U) (Fin 81))
    (x : Fin 81) (T : FixedTargetCompositionTrace (P.complement x)) :
    preE7CharacterRho * 81 ≤ ((evenWidth 81 : ℝ) - 2) / 8 -
      (fixedTargetCompositionGamma * T.envelope.abelianLength + P.bottomFullSlope) := by
  have hlen := P.complementTrace_abelianLength_le_fullLinearOmega hp x
    (p := 3) (d := 4) Nat.prime_three (by decide) (by norm_num) T
  rw [CFSGPrimitiveAffineOrderTracePilot.selected_GL_four_three] at hlen
  have hlenR : (T.envelope.abelianLength : ℝ) ≤ 17 := by exact_mod_cast hlen
  have hg0 : 0 ≤ fixedTargetCompositionGamma := by
    unfold fixedTargetCompositionGamma
    exact div_nonneg (Real.logb_nonneg (by norm_num) (by norm_num)) (by norm_num)
  have hg : fixedTargetCompositionGamma < (8 : ℝ) / 15 := by
    unfold fixedTargetCompositionGamma
    have h := RepeatedMarkerProfileBound.logb_two_three_lt
    linarith
  have hb := P.bottomFullSlope_le_fixedTargetGamma
  have he := mul_le_mul_of_nonneg_left hlenR hg0
  norm_num [preE7CharacterRho, evenWidth, halfDegree]
  nlinarith

noncomputable def source
    (U : PreE7NonPairActionClass 81)
    (hp : MulAction.IsPreprimitive (preE7NonPairAction 81 U) (Fin 81))
    (P : PrimitiveAffineProfile (preE7NonPairAction 81 U) (Fin 81)) :
    PreE7RankTailOwnerSourceData 81 U := by
  let x : Fin 81 := ⟨0, by decide⟩
  let C := P.elementaryChart hp
  let T := FixedTargetCompositionTrace.canonical (P.complement x)
  exact CFSGPrimitiveAffineFullTraceSource.rankTailOwnerSourceDataOfMargin
    (by decide) (by decide) hp P x C T (exponent_margin U P hp x T)

end CFSGPrimitiveAffineEightyOneOrderSource
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu
