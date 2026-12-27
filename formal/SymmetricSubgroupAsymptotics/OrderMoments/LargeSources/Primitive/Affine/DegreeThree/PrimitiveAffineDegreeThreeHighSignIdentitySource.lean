
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeThree.PrimitiveAffineDegreeThreeHighSignIdentitySource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeThree.PrimitiveAffineDegreeThreeSignedQuotientSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.RelativeCompleteSourceEnvelope

/-!
# Weighted sources: `PrimitiveAffineDegreeThreeHighSignIdentitySource`

The weighted large residual sector needs the classification sources of `PrimitiveAffineDegreeThreeHighSignIdentitySource`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineDegreeThreeHighSignIdentitySource`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineDegreeThreeHighSignIdentitySource`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding CertifiedFourPairCharacterModel CertifiedFourPairCharacterModel.quotientGrowthPackage CertifiedFourPairCharacterModel.quotientSummedPackage CertifiedFourPairCharacterModel.source CertifiedFourPairEasyModel CertifiedFourPairEasyModel.quotientGrowthPackage CertifiedFourPairEasyModel.quotientSummedEnvelope CertifiedFourPairEasyModel.quotientSummedPackage CertifiedFourPairEasyModel.source DegreeSixSelfComparatorSource.source FourPairGrowthNumerics FourPairGrowthNumerics.cold_le FourPairGrowthNumerics.comapEquiv FourPairGrowthNumerics.degree_le_six FourPairGrowthNumerics.degree_two_le FourPairGrowthNumerics.eta_eq_zero FourPairGrowthNumerics.main_le FourPairGrowthNumerics.theta_le PreE7AbstractS4Source PreE7AbstractS4Source.toRankTailOwnerSource PreE7CentralProductRankTailData PreE7CentralProductRankTailData.quotientSummedEnvelope PreE7CompleteCharacterIntervalNumerics PreE7CompleteCharacterIntervalNumerics.toRankTailSourceOrYonedaTop PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7DegreeEightCentralProductSource.rankTailOwnerSource PreE7DegreeSixCentralProductSource PreE7DegreeSixS3C2Source PreE7DegreeSixS3C2Source.source PreE7DegreeSixS3Source PreE7DegreeSixS3Source.source PreE7DegreeTwoPairQuotientGrowthPackage PreE7DegreeTwoPairQuotientGrowthPackage.comapEquiv PreE7DegreeTwoPairQuotientGrowthPackage.exceptionalGrowth PreE7DegreeTwoPairQuotientGrowthPackage.ofZero PreE7DegreeTwoPairQuotientGrowthPackage.package PreE7DegreeTwoPairQuotientSummedEnvelope PreE7DegreeTwoPairQuotientSummedEnvelope.R PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.comapEquiv PreE7DegreeTwoPairQuotientSummedEnvelope.eta PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.finiteR PreE7DegreeTwoPairQuotientSummedEnvelope.groupR PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.summed PreE7DegreeTwoPairQuotientSummedEnvelope.theta PreE7DegreeTwoPairQuotientSummedPackage PreE7DegreeTwoPairQuotientSummedPackage.action PreE7DegreeTwoPairQuotientSummedPackage.action_injective PreE7DegreeTwoPairQuotientSummedPackage.comapEquiv PreE7DegreeTwoPairQuotientSummedPackage.envelope PreE7DegreeTwoPairQuotientSummedPackage.v PreE7DegreeTwoPairSummedSource PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_le_D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.delta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.eta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.parameters PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.summed PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.theta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.NumericalMargin PreE7DegreeTwoPairSummedSource.NumericalMargin.D PreE7DegreeTwoPairSummedSource.NumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.NumericalMargin.combinedEta PreE7DegreeTwoPairSummedSource.NumericalMargin.combined_summed PreE7DegreeTwoPairSummedSource.NumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.NumericalMargin.delta PreE7DegreeTwoPairSummedSource.NumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.NumericalMargin.parameters PreE7DegreeTwoPairSummedSource.NumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.NumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.R PreE7DegreeTwoPairSummedSource.action PreE7DegreeTwoPairSummedSource.action_injective PreE7DegreeTwoPairSummedSource.coldCoefficient PreE7DegreeTwoPairSummedSource.eta PreE7DegreeTwoPairSummedSource.exceptionalRaw PreE7DegreeTwoPairSummedSource.exceptionalScalar PreE7DegreeTwoPairSummedSource.finiteR PreE7DegreeTwoPairSummedSource.groupR PreE7DegreeTwoPairSummedSource.mainCoefficient PreE7DegreeTwoPairSummedSource.summed PreE7DegreeTwoPairSummedSource.theta PreE7DegreeTwoPairSummedSource.toResidualChoice PreE7DegreeTwoPairSummedSource.toResidualChoiceAdditive PreE7DegreeTwoPairSummedSource.v PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SelfComparatorSource PreE7SelfComparatorSource.toRankTailSourceOrYonedaTop PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PreE7SmallAdditiveData.quotientSummedEnvelope PreE7UniformQuotientTailSourceData PreE7UniformQuotientTailSourceData.toRankTailSourceOrYonedaTop PreE7Y1ActionCertificate.quotientSummedEnvelope PrimitiveAffineCyclicSource.toRankTailOwnerSource PrimitiveAffineDegreeNineCentralSource.toRankTailOwnerSource PrimitiveAffineDegreeSixOddIndexTailSource.source PrimitiveAffineDegreeTwentyFiveCentralSource.toRankTailOwnerSource PrimitiveAffineDimensionOrderTailSource.toRankTailOwnerSource PrimitiveAffineImprimitiveBlockTransfer.ComponentSource PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientPairChart PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientPairChart.pullbackGrowthPackage PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientSourceData PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientSourceData.source PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData.consume PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData.residualSource PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData.source PrimitiveAffineImprimitiveBlockTransfer.boundedCompleteCharacterSource PrimitiveAffineImprimitiveBlockTransfer.degreeFiveCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeFiveFourTranslationSource PrimitiveAffineImprimitiveBlockTransfer.degreeFourCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeThreeEightTranslationSource PrimitiveAffineImprimitiveBlockTransfer.degreeThreeFourBlockNonbinaryGrowthNumerics PrimitiveAffineImprimitiveBlockTransfer.degreeThreeFourBlockNonbinaryGrowthPackage PrimitiveAffineImprimitiveBlockTransfer.degreeThreeIdentitySignedQuotientSource PrimitiveAffineImprimitiveBlockTransfer.degreeThreeSixOrTwelveHighSignIdentitySource PrimitiveAffineImprimitiveBlockTransfer.prependSignedQuotientSummedSource PrimitiveAffineImprimitiveBlockTransfer.topTranslationLayerSource PrimitiveAffineImprimitiveBlockTransfer.translationLayerSource PrimitiveAffineImprimitiveBlockTransfer.translationLayerSourceOver PrimitiveAffineMediumOddSource.primitiveAffineMediumOdd_rankTailOwnerSourceData PrimitiveAffineMediumOddSource.source121 PrimitiveAffineMediumOddSource.source125 PrimitiveAffineMediumOddSource.source169 PrimitiveAffineMediumOddSource.source243 PrimitiveAffineMediumOddSource.source289 PrimitiveAffineNonsolubleSource.rankTailOwnerSourceDataOfMargin PrimitiveAffineOrderTailSource.toRankTailOwnerSource PrimitiveAffinePrimeDegreeSource.cyclicOwner PrimitiveAffineSolubleOddOrderSource.toRankTailOwnerSource PrimitiveAffineSolubleSource.toRankTailOwnerSource PublishedDegreeTwoFourPairRow PublishedDegreeTwoFourPairRow.growthNumerics PublishedDegreeTwoFourPairRow.quotientGrowthPackage PublishedDegreeTwoFourPairRow.quotientGrowthPackage_package PublishedDegreeTwoFourPairRow.quotientSummedPackage PublishedDegreeTwoFourPairRow.source PublishedFourPairCentralModel PublishedFourPairCentralModel.quotientGrowthPackage PublishedFourPairCentralModel.quotientSummedEnvelope PublishedFourPairCentralModel.quotientSummedPackage PublishedFourPairCentralModel.source PublishedThreePairCentralModel PublishedThreePairEasyModel PublishedThreePairEasyModel.source RelativeCompleteSourceEnvelope.toRankTailSourceOrYonedaTopOfMargin degreeTwoFourPairLiteralGrowthNumerics degreeTwoFourPairLiteralGrowthPackage degreeTwoFourPairLiteralGrowthPackage_package degreeTwoFourPairLiteralPackage degreeTwoFourPairRepresentativeGrowthNumerics degreeTwoFourPairRepresentativeGrowthPackage degreeTwoFourPairRepresentativeGrowthPackage_package degreeTwoFourPairRepresentativePackage degreeTwoFourPairSource preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop primitiveAffineEvenSoluble_rankTailOwnerSourceData primitiveAffineLarge_rankTailOwnerSourceData primitiveAffinePrimeDegree_rankTailOwnerSourceData primitiveAffineSolubleSmallCentral_rankTailOwnerSourceData
namespace PrimitiveAffineImprimitiveBlockTransfer
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer hiding ComponentSource DegreeThreeSignedQuotientPairChart DegreeThreeSignedQuotientPairChart.pullbackGrowthPackage DegreeThreeSignedQuotientSourceData DegreeThreeSignedQuotientSourceData.source PreE7PrimitiveAffineExceptionalCellConsumerData PreE7PrimitiveAffineExceptionalCellConsumerData.consume PreE7PrimitiveAffineExceptionalCellConsumerData.residualSource PreE7PrimitiveAffineImprimitiveComponentSourceData PreE7PrimitiveAffineImprimitiveComponentSourceData.source boundedCompleteCharacterSource degreeFiveCharacterIntervalSource degreeFiveFourTranslationSource degreeFourCharacterIntervalSource degreeThreeEightTranslationSource degreeThreeFourBlockNonbinaryGrowthNumerics degreeThreeFourBlockNonbinaryGrowthPackage degreeThreeIdentitySignedQuotientSource degreeThreeSixOrTwelveHighSignIdentitySource prependSignedQuotientSummedSource topTranslationLayerSource translationLayerSource translationLayerSourceOver
variable {w : ℕ} {U : PreE7NonPairActionClass w}
  {basePoint : Fin w}
  (block : OriginalMinimalBlock
    (A := preE7NonPairAction w U) basePoint)
  (P : PrimitiveAffineProfile block.Component block.Fibre)
  [Nontrivial block.Fibre]
/-- The high-sign post-four branch closes on the faithful literal signed
quotient action of degree twice the block count. -/
noncomputable def degreeThreeSixOrTwelveHighSignIdentitySource
    (hTraceyHalf : TraceyAffineHalfInducedModuleInput)
    (hTraceyLog : TraceyAffineInducedModuleInput)
    (hTraceyRefined : TraceyRefinedInducedModuleInput)
    (hTraceyPerm : TraceyPermutationGeneratorInput)
    (hr : Nat.card block.Fibre = 3)
    (hcomponent : Nat.card block.Component = 6)
    (hsize :
      (Nat.card block.Points = 6 ∧
        2 ≤ Nat.card (BinaryPairFrame.CoordinateSign
          (degreeThreeSignedQuotientPairFrame block P hr))) ∨
      (Nat.card block.Points = 12 ∧
        3 ≤ Nat.card (BinaryPairFrame.CoordinateSign
          (degreeThreeSignedQuotientPairFrame block P hr))) ∨
      (Nat.card block.Points = 18 ∧
        6 ≤ Nat.card (BinaryPairFrame.CoordinateSign
          (degreeThreeSignedQuotientPairFrame block P hr)))) :
    PreE7RankTailSourceOrYonedaTopData w U := by
  let H := degreeThreeHighSignJointCapacity block P hTraceyHalf hTraceyLog
    hTraceyRefined hTraceyPerm hr hcomponent hsize
  let Q := RelativeCompleteSourceEnvelope.identity
    (preE7NonPairAction w U ⧸ E block P) (quotientDegree block)
    (quotientAction block P) (quotientAction_injective block P)
  let T := translationLayerEnvelopeOver block P H Q
  have hpd := degreeThree_translation_prime_dim block P hr
  have hp : P.p = 3 := by
    simpa only [localTranslationChart] using! hpd.1
  have hs : Nat.card block.Points = 6 ∨ Nat.card block.Points = 12 ∨
      Nat.card block.Points = 18 := by
    rcases hsize with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩
    · exact Or.inl hs
    · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr hs)
  have hs2 : 2 ≤ Nat.card block.Points := by
    rcases hs with h | h | h <;> omega
  have hv2 : 2 ≤ quotientDegree block := by
    rw [degreeThree_quotientDegree_eq_twice_blocks block hr]
    omega
  have hw : w = 3 * Nat.card block.Points := by
    simpa only [hr] using! width_eq block
  have hcoeff0 := translationLayerJointCapacity_coefficient_le block P
    hTraceyHalf hTraceyLog hTraceyRefined hTraceyPerm
  have hcoeff : H.coefficient ≤ (3 : ℝ) ^
      traceyAffineCoefficientExponent 1 (Nat.card block.Points)
        (traceyInducedGeneratorCeiling 1 (Nat.card block.Points))
        (traceyPermutationGeneratorCeiling w) w 3 := by
    rw [degreeThreeHighSignJointCapacity_coefficient_eq]
    simpa only [hpd.1, hpd.2, hp, Fintype.card_eq_nat_card] using! hcoeff0
  have hD := degreeThreeTranslationCoefficient_bound
    (Nat.card block.Points) w hs2 hw H.coefficient hcoeff
  have hM : RelativeCompleteSourceEnvelope.PreE7Margin T := by
    refine
    { eta_nonneg := ?_
      seedDegree_two_le := ?_
      margin := ?_
      coefficient_bound := ?_ }
    · change 0 ≤ Real.logb 2 (elementaryChart block P).p /
          (elementaryChart block P).p * H.capacity + 0
      have hlog : 0 ≤ Real.logb 2 (elementaryChart block P).p :=
        Real.logb_nonneg (by norm_num)
          (by exact_mod_cast (elementaryChart block P).p_prime.one_le)
      exact add_nonneg
        (mul_nonneg (div_nonneg hlog (by positivity)) H.capacity_nonneg)
        le_rfl
    · simpa only [T, translationLayerEnvelopeOver_v, Q,
        RelativeCompleteSourceEnvelope.identity] using! hv2
    · have hep : (elementaryChart block P).p = 3 := by
        simpa only [elementaryChart] using! hp
      have hcap : H.capacity = 1 := by
        exact degreeThreeHighSignJointCapacity_capacity block P
          hTraceyHalf hTraceyLog hTraceyRefined hTraceyPerm
            hr hcomponent hsize
      have hlog : Real.logb 2 3 ≤ 8 / 5 := by
        have hpow : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ) := by norm_num
        have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
          (by positivity : (0 : ℝ) < (3 : ℝ) ^ (5 : ℕ)) hpow
        simp only [Real.logb_pow,
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
        exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).2 (by
          simpa only [mul_comm] using! le_of_lt h)
      have hcost : Real.logb 2 3 / 3 * H.capacity ≤ 8 / 15 := by
        rw [hcap]
        simpa only [mul_one] using!
          (show Real.logb 2 3 / 3 ≤ 8 / 15 by linarith)
      have hq := degreeThree_quotientDegree_eq_twice_blocks block hr
      have hraw : preE7CharacterRho * w ≤
          ((evenWidth w : ℝ) - quotientDegree block) / 8 -
            Real.logb 2 3 / 3 * H.capacity := by
        rcases hs with hs | hs | hs
        · have hw18 : w = 18 := by simpa only [hs] using! hw
          have hq12 : quotientDegree block = 12 := by simpa only [hs] using! hq
          have hw18R : (w : ℝ) = 18 := by exact_mod_cast hw18
          have heven18R : (evenWidth w : ℝ) = 18 := by
            rw [hw18]
            norm_num [evenWidth, halfDegree]
          have hq12R : (quotientDegree block : ℝ) = 12 := by
            exact_mod_cast hq12
          rw [hw18R, heven18R, hq12R]
          norm_num [preE7CharacterRho]
          linarith
        · have hw36 : w = 36 := by simpa only [hs] using! hw
          have hq24 : quotientDegree block = 24 := by simpa only [hs] using! hq
          have hw36R : (w : ℝ) = 36 := by exact_mod_cast hw36
          have heven36R : (evenWidth w : ℝ) = 36 := by
            rw [hw36]
            norm_num [evenWidth, halfDegree]
          have hq24R : (quotientDegree block : ℝ) = 24 := by
            exact_mod_cast hq24
          rw [hw36R, heven36R, hq24R]
          norm_num [preE7CharacterRho]
          linarith
        · have hw54 : w = 54 := by simpa only [hs] using! hw
          have hq36 : quotientDegree block = 36 := by simpa only [hs] using! hq
          have hw54R : (w : ℝ) = 54 := by exact_mod_cast hw54
          have heven54R : (evenWidth w : ℝ) = 54 := by
            rw [hw54]
            norm_num [evenWidth, halfDegree]
          have hq36R : (quotientDegree block : ℝ) = 36 := by
            exact_mod_cast hq36
          rw [hw54R, heven54R, hq36R]
          norm_num [preE7CharacterRho]
          linarith
      simpa only [T, translationLayerEnvelopeOver_v,
        translationLayerEnvelopeOver_eta, Q,
        RelativeCompleteSourceEnvelope.identity, hep, add_zero] using! hraw
    · intro b
      simpa only [T, translationLayerEnvelopeOver_coefficient, Q,
        RelativeCompleteSourceEnvelope.identity, mul_one] using! hD b
  let D : DegreeThreeSignedQuotientSourceData block P H :=
    { quotientEnvelope := Q
      ambientMargin := by simpa only [T] using! hM }
  exact DegreeThreeSignedQuotientSourceData.source block P D

end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
