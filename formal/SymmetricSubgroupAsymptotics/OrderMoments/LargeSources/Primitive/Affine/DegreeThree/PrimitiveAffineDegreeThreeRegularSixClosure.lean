
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeThree.PrimitiveAffineDegreeThreeRegularSixClosure
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeThree.PrimitiveAffineDegreeThreeResidualAssembly
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.PrimitiveAffineTopTranslationSource

/-!
# Weighted sources: `PrimitiveAffineDegreeThreeRegularSixClosure`

The weighted large residual sector needs the classification sources of `PrimitiveAffineDegreeThreeRegularSixClosure`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineDegreeThreeRegularSixClosure`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineDegreeThreeRegularSixClosure`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding DegreeSixNormalComparatorSource.source DegreeSixSelfComparatorSource.source PreE7CompleteCharacterIntervalNumerics PreE7CompleteCharacterIntervalNumerics.toRankTailSourceOrYonedaTop PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7DegreeSixS3C2Source PreE7DegreeSixS3C2Source.source PreE7DegreeSixS3ProductSource PreE7DegreeSixS3ProductSource.source PreE7DegreeSixS3Source PreE7DegreeSixS3Source.source PreE7DegreeSixS3WreathSource PreE7DegreeSixS3WreathSource.source PreE7DegreeSixThreeSquaredC4Source PreE7DegreeSixThreeSquaredC4Source.source PreE7DegreeTwoPairQuotientSummedEnvelope PreE7DegreeTwoPairQuotientSummedEnvelope.R PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.eta PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.finiteR PreE7DegreeTwoPairQuotientSummedEnvelope.groupR PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.summed PreE7DegreeTwoPairQuotientSummedEnvelope.theta PreE7DegreeTwoPairSummedSource PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_le_D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.delta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.eta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.parameters PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.summed PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.theta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.NumericalMargin PreE7DegreeTwoPairSummedSource.NumericalMargin.D PreE7DegreeTwoPairSummedSource.NumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.NumericalMargin.combinedEta PreE7DegreeTwoPairSummedSource.NumericalMargin.combined_summed PreE7DegreeTwoPairSummedSource.NumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.NumericalMargin.delta PreE7DegreeTwoPairSummedSource.NumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.NumericalMargin.parameters PreE7DegreeTwoPairSummedSource.NumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.NumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.R PreE7DegreeTwoPairSummedSource.action PreE7DegreeTwoPairSummedSource.action_injective PreE7DegreeTwoPairSummedSource.coldCoefficient PreE7DegreeTwoPairSummedSource.eta PreE7DegreeTwoPairSummedSource.exceptionalRaw PreE7DegreeTwoPairSummedSource.exceptionalScalar PreE7DegreeTwoPairSummedSource.finiteR PreE7DegreeTwoPairSummedSource.groupR PreE7DegreeTwoPairSummedSource.mainCoefficient PreE7DegreeTwoPairSummedSource.summed PreE7DegreeTwoPairSummedSource.theta PreE7DegreeTwoPairSummedSource.toResidualChoice PreE7DegreeTwoPairSummedSource.toResidualChoiceAdditive PreE7DegreeTwoPairSummedSource.v PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SelfComparatorSource PreE7SelfComparatorSource.toRankTailSourceOrYonedaTop PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PreE7UniformQuotientTailSourceData PreE7UniformQuotientTailSourceData.toRankTailSourceOrYonedaTop PrimitiveAffineCyclicSource.toRankTailOwnerSource PrimitiveAffineDegreeNineCentralSource.toRankTailOwnerSource PrimitiveAffineDegreeSixOddIndexTailSource.source PrimitiveAffineDegreeTwentyFiveCentralSource.toRankTailOwnerSource PrimitiveAffineDimensionOrderTailSource.toRankTailOwnerSource PrimitiveAffineImprimitiveBlockTransfer.ComponentSource PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeExactS3ResidualSource PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeRegularSixResidualSource PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientSourceData PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientSourceData.source PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData.consume PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData.residualSource PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData.source PrimitiveAffineImprimitiveBlockTransfer.boundedCompleteCharacterSource PrimitiveAffineImprimitiveBlockTransfer.degreeFiveCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeFiveFourTranslationSource PrimitiveAffineImprimitiveBlockTransfer.degreeFiveResidualCharacterSource PrimitiveAffineImprimitiveBlockTransfer.degreeFourCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeNineResidualCharacterSource PrimitiveAffineImprimitiveBlockTransfer.degreeNineWholeCoreCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeSixSource_of_publishedClassification PrimitiveAffineImprimitiveBlockTransfer.degreeSixSource_of_three_by_two_trivialSigns PrimitiveAffineImprimitiveBlockTransfer.degreeThreeEightTranslationSource PrimitiveAffineImprimitiveBlockTransfer.degreeThreeRegularSixResidualSource PrimitiveAffineImprimitiveBlockTransfer.degreeThreeRegularSixSource PrimitiveAffineImprimitiveBlockTransfer.degreeThreeResidualSource_of_endpoints PrimitiveAffineImprimitiveBlockTransfer.prependSignedQuotientSummedSource PrimitiveAffineImprimitiveBlockTransfer.topTranslationLayerSource PrimitiveAffineImprimitiveBlockTransfer.translationLayerSource PrimitiveAffineImprimitiveBlockTransfer.translationLayerSourceOver PrimitiveAffineMediumOddSource.primitiveAffineMediumOdd_rankTailOwnerSourceData PrimitiveAffineMediumOddSource.source121 PrimitiveAffineMediumOddSource.source125 PrimitiveAffineMediumOddSource.source169 PrimitiveAffineMediumOddSource.source243 PrimitiveAffineMediumOddSource.source289 PrimitiveAffineNonsolubleSource.rankTailOwnerSourceDataOfMargin PrimitiveAffineOrderTailSource.toRankTailOwnerSource PrimitiveAffinePrimeDegreeSource.cyclicOwner PrimitiveAffineResidualDegreeSource PrimitiveAffineSolubleOddOrderSource.toRankTailOwnerSource PrimitiveAffineSolubleSource.toRankTailOwnerSource PublishedDegreeSixThreeByTwoAffineModel PublishedDegreeSixThreeByTwoAffineModel.source RelativeCompleteSourceEnvelope.toRankTailSourceOrYonedaTopOfMargin preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop primitiveAffineEvenSoluble_rankTailOwnerSourceData primitiveAffineLarge_rankTailOwnerSourceData primitiveAffinePrimeDegree_rankTailOwnerSourceData primitiveAffineSolubleSmallCentral_rankTailOwnerSourceData
namespace PrimitiveAffineImprimitiveBlockTransfer
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer hiding ComponentSource DegreeThreeExactS3ResidualSource DegreeThreeRegularSixResidualSource DegreeThreeSignedQuotientSourceData DegreeThreeSignedQuotientSourceData.source PreE7PrimitiveAffineExceptionalCellConsumerData PreE7PrimitiveAffineExceptionalCellConsumerData.consume PreE7PrimitiveAffineExceptionalCellConsumerData.residualSource PreE7PrimitiveAffineImprimitiveComponentSourceData PreE7PrimitiveAffineImprimitiveComponentSourceData.source boundedCompleteCharacterSource degreeFiveCharacterIntervalSource degreeFiveFourTranslationSource degreeFiveResidualCharacterSource degreeFourCharacterIntervalSource degreeNineResidualCharacterSource degreeNineWholeCoreCharacterIntervalSource degreeSixSource_of_publishedClassification degreeSixSource_of_three_by_two_trivialSigns degreeThreeEightTranslationSource degreeThreeRegularSixResidualSource degreeThreeRegularSixSource degreeThreeResidualSource_of_endpoints prependSignedQuotientSummedSource topTranslationLayerSource translationLayerSource translationLayerSourceOver
variable {w : ℕ} {U : PreE7NonPairActionClass w}
  {basePoint : Fin w}
  (block : OriginalMinimalBlock
    (A := preE7NonPairAction w U) basePoint)
  (P : PrimitiveAffineProfile block.Component block.Fibre)
  [Nontrivial block.Fibre]
/-- The regular-C3, six-block cell has a complete ambient source.  The
terminal action is the faithful action on the six actual blocks; the sharp
capacity is two and the original ternary incidence coefficient is paid by
the common degree-three coefficient theorem. -/
noncomputable def degreeThreeRegularSixSource
    (hTraceyHalf : TraceyAffineHalfInducedModuleInput)
    (hTraceyLog : TraceyAffineInducedModuleInput)
    (hTraceyRefined : TraceyRefinedInducedModuleInput)
    (hTraceyPerm : TraceyPermutationGeneratorInput)
    (hr : Nat.card block.Fibre = 3)
    (hs : Nat.card block.Points = 6)
    (hcomponent : Nat.card block.Component ∣ 3) :
    PreE7RankTailSourceOrYonedaTopData w U := by
  let H₀ := translationLayerJointCapacity block P hTraceyHalf hTraceyLog
    hTraceyRefined hTraceyPerm
  let H := degreeThreeRegularSixJointCapacity block P hTraceyHalf hTraceyLog
    hTraceyRefined hTraceyPerm hr hs
  have hpd := degreeThree_translation_prime_dim block P hr
  have hs2 : 2 ≤ Nat.card block.Points := block.degrees_ge_two.2
  have hw : w = 3 * Nat.card block.Points := by
    simpa only [hr] using! width_eq block
  have hcoeff₀ := translationLayerJointCapacity_coefficient_le block P
    hTraceyHalf hTraceyLog hTraceyRefined hTraceyPerm
  have hp : P.p = 3 := by
    simpa only [localTranslationChart] using! hpd.1
  have hcoeff : H₀.coefficient ≤ (3 : ℝ) ^
      traceyAffineCoefficientExponent 1 (Nat.card block.Points)
        (traceyInducedGeneratorCeiling 1 (Nat.card block.Points))
        (traceyPermutationGeneratorCeiling w) w 3 := by
    simpa only [H₀, hpd.1, hpd.2, hp, Fintype.card_eq_nat_card] using! hcoeff₀
  have hD₀ := degreeThreeTranslationCoefficient_bound
    (Nat.card block.Points) w hs2 hw H₀.coefficient hcoeff
  have hD : ∀ b : ℕ, H.coefficient ≤
      (2 : ℝ) ^ (affineComponentWidthCost w +
        8 * (w : ℝ) * Real.logb 2 (b + 1)) := by
    intro b
    simpa only [H, degreeThreeRegularSixJointCapacity_coefficient, H₀] using!
      hD₀ b
  have hlocal : ∀ q : LocalQuotient block P, q = 1 :=
    degreeThree_localQuotient_eq_one_of_component_dvd_three
      block P hr hcomponent
  have hm : preE7CharacterRho * w ≤
      ((evenWidth w : ℝ) - Nat.card block.Points) / 8 -
        Real.logb 2 (elementaryChart block P).p /
          (elementaryChart block P).p * H.capacity := by
    have hw18 : w = 18 := by
      simpa only [hs] using! hw
    have hwR : (w : ℝ) = 18 := by exact_mod_cast hw18
    have heven : evenWidth w = 18 := by
      rw [hw18]
      norm_num [evenWidth, halfDegree]
    have hsR : (Nat.card block.Points : ℝ) = 6 := by exact_mod_cast hs
    have hep : (elementaryChart block P).p = 3 := by
      simpa only [elementaryChart, localTranslationChart] using! hpd.1
    have hHcap : H.capacity = 2 := by
      exact degreeThreeRegularSixJointCapacity_capacity block P
        hTraceyHalf hTraceyLog hTraceyRefined hTraceyPerm hr hs
    have hlog2 : Real.logb 2 3 ≤ 2 := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 4)
      simpa [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
        Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using! h
    rw [hwR, heven, hsR, hHcap, hep]
    norm_num [preE7CharacterRho]
    linarith
  exact topTranslationLayerSource block P hlocal H hs2 hm hD

/-- The required residual-lane function, with no project-owned premise. -/
noncomputable def degreeThreeRegularSixResidualSource
    (hTraceyHalf : TraceyAffineHalfInducedModuleInput)
    (hTraceyLog : TraceyAffineInducedModuleInput)
    (hTraceyRefined : TraceyRefinedInducedModuleInput)
    (hTraceyPerm : TraceyPermutationGeneratorInput) :
    DegreeThreeRegularSixResidualSource := by
  intro w U hw basePoint block P hres hr hs hcomponent
  letI : Nontrivial block.Fibre :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hr]; norm_num)
  exact degreeThreeRegularSixSource block P hTraceyHalf hTraceyLog
    hTraceyRefined hTraceyPerm hr hs hcomponent

end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
