
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeThree.PrimitiveAffineDegreeThreeFourBlockNonbinaryClosure
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeThree.PrimitiveAffineDegreeThreeFourBlockPairPackage
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeThree.PrimitiveAffineDegreeThreePairNumericalLift
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoFourPairsGrowthNumerics
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairQuotientPackage
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairSummedSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoRawExceptionalGrowth

/-!
# Weighted sources: `PrimitiveAffineDegreeThreeFourBlockNonbinaryClosure`

The weighted large residual sector needs the classification sources of `PrimitiveAffineDegreeThreeFourBlockNonbinaryClosure`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineDegreeThreeFourBlockNonbinaryClosure`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineDegreeThreeFourBlockNonbinaryClosure`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding CertifiedFourPairCharacterModel CertifiedFourPairCharacterModel.quotientGrowthPackage CertifiedFourPairCharacterModel.quotientSummedPackage CertifiedFourPairCharacterModel.source CertifiedFourPairEasyModel CertifiedFourPairEasyModel.quotientGrowthPackage CertifiedFourPairEasyModel.quotientSummedEnvelope CertifiedFourPairEasyModel.quotientSummedPackage CertifiedFourPairEasyModel.source DegreeSixSelfComparatorSource.source FourPairGrowthNumerics FourPairGrowthNumerics.cold_le FourPairGrowthNumerics.comapEquiv FourPairGrowthNumerics.degree_le_six FourPairGrowthNumerics.degree_two_le FourPairGrowthNumerics.eta_eq_zero FourPairGrowthNumerics.main_le FourPairGrowthNumerics.theta_le PreE7AbstractS4Source PreE7AbstractS4Source.toRankTailOwnerSource PreE7CentralProductRankTailData PreE7CentralProductRankTailData.quotientSummedEnvelope PreE7CompleteCharacterIntervalNumerics PreE7CompleteCharacterIntervalNumerics.toRankTailSourceOrYonedaTop PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7DegreeEightCentralProductSource.rankTailOwnerSource PreE7DegreeSixCentralProductSource PreE7DegreeSixS3C2Source PreE7DegreeSixS3C2Source.source PreE7DegreeSixS3Source PreE7DegreeSixS3Source.source PreE7DegreeTwoPairQuotientGrowthPackage PreE7DegreeTwoPairQuotientGrowthPackage.comapEquiv PreE7DegreeTwoPairQuotientGrowthPackage.exceptionalGrowth PreE7DegreeTwoPairQuotientGrowthPackage.ofZero PreE7DegreeTwoPairQuotientGrowthPackage.package PreE7DegreeTwoPairQuotientSummedEnvelope PreE7DegreeTwoPairQuotientSummedEnvelope.R PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.comapEquiv PreE7DegreeTwoPairQuotientSummedEnvelope.eta PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.finiteR PreE7DegreeTwoPairQuotientSummedEnvelope.groupR PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.summed PreE7DegreeTwoPairQuotientSummedEnvelope.theta PreE7DegreeTwoPairQuotientSummedPackage PreE7DegreeTwoPairQuotientSummedPackage.action PreE7DegreeTwoPairQuotientSummedPackage.action_injective PreE7DegreeTwoPairQuotientSummedPackage.comapEquiv PreE7DegreeTwoPairQuotientSummedPackage.envelope PreE7DegreeTwoPairQuotientSummedPackage.v PreE7DegreeTwoPairSummedSource PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_le_D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.delta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.eta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.parameters PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.summed PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.theta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.NumericalMargin PreE7DegreeTwoPairSummedSource.NumericalMargin.D PreE7DegreeTwoPairSummedSource.NumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.NumericalMargin.combinedEta PreE7DegreeTwoPairSummedSource.NumericalMargin.combined_summed PreE7DegreeTwoPairSummedSource.NumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.NumericalMargin.delta PreE7DegreeTwoPairSummedSource.NumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.NumericalMargin.parameters PreE7DegreeTwoPairSummedSource.NumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.NumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.R PreE7DegreeTwoPairSummedSource.action PreE7DegreeTwoPairSummedSource.action_injective PreE7DegreeTwoPairSummedSource.coldCoefficient PreE7DegreeTwoPairSummedSource.eta PreE7DegreeTwoPairSummedSource.exceptionalRaw PreE7DegreeTwoPairSummedSource.exceptionalScalar PreE7DegreeTwoPairSummedSource.finiteR PreE7DegreeTwoPairSummedSource.groupR PreE7DegreeTwoPairSummedSource.mainCoefficient PreE7DegreeTwoPairSummedSource.summed PreE7DegreeTwoPairSummedSource.theta PreE7DegreeTwoPairSummedSource.toResidualChoice PreE7DegreeTwoPairSummedSource.toResidualChoiceAdditive PreE7DegreeTwoPairSummedSource.v PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SelfComparatorSource PreE7SelfComparatorSource.toRankTailSourceOrYonedaTop PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PreE7SmallAdditiveData.quotientSummedEnvelope PreE7UniformQuotientTailSourceData PreE7UniformQuotientTailSourceData.toRankTailSourceOrYonedaTop PreE7Y1ActionCertificate.quotientSummedEnvelope PrimitiveAffineCyclicSource.toRankTailOwnerSource PrimitiveAffineDegreeNineCentralSource.toRankTailOwnerSource PrimitiveAffineDegreeSixOddIndexTailSource.source PrimitiveAffineDegreeTwentyFiveCentralSource.toRankTailOwnerSource PrimitiveAffineDimensionOrderTailSource.toRankTailOwnerSource PrimitiveAffineImprimitiveBlockTransfer.ComponentSource PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.D PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.D_nonneg PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.T PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.T_le_D PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.T_nonneg PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.alpha PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.alpha_eq PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.coldCoefficient_le PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.cutoff PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.delta PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.eta PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.eta_le PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.mainCoefficient_le PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.margin PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.parameters PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.source PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.theta PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.theta_le PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.total_growth PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.width_upper PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientPairChart PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientPairChart.pullbackGrowthPackage PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientSourceData PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientSourceData.source PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData.consume PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData.residualSource PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData.source PrimitiveAffineImprimitiveBlockTransfer.boundedCompleteCharacterSource PrimitiveAffineImprimitiveBlockTransfer.degreeFiveCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeFiveFourTranslationSource PrimitiveAffineImprimitiveBlockTransfer.degreeFourCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeThreeEightTranslationSource PrimitiveAffineImprimitiveBlockTransfer.degreeThreeFourBlockNonbinaryAdditiveNumerics PrimitiveAffineImprimitiveBlockTransfer.degreeThreeFourBlockNonbinaryGrowthNumerics PrimitiveAffineImprimitiveBlockTransfer.degreeThreeFourBlockNonbinaryGrowthPackage PrimitiveAffineImprimitiveBlockTransfer.degreeThreeFourBlockNonbinarySource PrimitiveAffineImprimitiveBlockTransfer.degreeThreeIdentitySignedQuotientSource PrimitiveAffineImprimitiveBlockTransfer.prependSignedQuotientGrowth_exceptional PrimitiveAffineImprimitiveBlockTransfer.prependSignedQuotientSummedSource PrimitiveAffineImprimitiveBlockTransfer.topTranslationLayerSource PrimitiveAffineImprimitiveBlockTransfer.translationLayerSource PrimitiveAffineImprimitiveBlockTransfer.translationLayerSourceOver PrimitiveAffineMediumOddSource.primitiveAffineMediumOdd_rankTailOwnerSourceData PrimitiveAffineMediumOddSource.source121 PrimitiveAffineMediumOddSource.source125 PrimitiveAffineMediumOddSource.source169 PrimitiveAffineMediumOddSource.source243 PrimitiveAffineMediumOddSource.source289 PrimitiveAffineNonsolubleSource.rankTailOwnerSourceDataOfMargin PrimitiveAffineOrderTailSource.toRankTailOwnerSource PrimitiveAffinePrimeDegreeSource.cyclicOwner PrimitiveAffineSolubleOddOrderSource.toRankTailOwnerSource PrimitiveAffineSolubleSource.toRankTailOwnerSource PublishedDegreeTwoFourPairRow PublishedDegreeTwoFourPairRow.growthNumerics PublishedDegreeTwoFourPairRow.quotientGrowthPackage PublishedDegreeTwoFourPairRow.quotientGrowthPackage_package PublishedDegreeTwoFourPairRow.quotientSummedPackage PublishedDegreeTwoFourPairRow.source PublishedFourPairCentralModel PublishedFourPairCentralModel.quotientGrowthPackage PublishedFourPairCentralModel.quotientSummedEnvelope PublishedFourPairCentralModel.quotientSummedPackage PublishedFourPairCentralModel.source PublishedThreePairCentralModel PublishedThreePairEasyModel PublishedThreePairEasyModel.source RelativeCompleteSourceEnvelope.toRankTailSourceOrYonedaTopOfMargin degreeTwoFourPairLiteralGrowthNumerics degreeTwoFourPairLiteralGrowthPackage degreeTwoFourPairLiteralGrowthPackage_package degreeTwoFourPairLiteralPackage degreeTwoFourPairRepresentativeGrowthNumerics degreeTwoFourPairRepresentativeGrowthPackage degreeTwoFourPairRepresentativeGrowthPackage_package degreeTwoFourPairRepresentativePackage degreeTwoFourPairSource preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop primitiveAffineEvenSoluble_rankTailOwnerSourceData primitiveAffineLarge_rankTailOwnerSourceData primitiveAffinePrimeDegree_rankTailOwnerSourceData primitiveAffineSolubleSmallCentral_rankTailOwnerSourceData
namespace PrimitiveAffineImprimitiveBlockTransfer
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer hiding ComponentSource DegreeThreeSignedQuotientAdditiveNumerics DegreeThreeSignedQuotientAdditiveNumerics.D DegreeThreeSignedQuotientAdditiveNumerics.D_nonneg DegreeThreeSignedQuotientAdditiveNumerics.T DegreeThreeSignedQuotientAdditiveNumerics.T_le_D DegreeThreeSignedQuotientAdditiveNumerics.T_nonneg DegreeThreeSignedQuotientAdditiveNumerics.alpha DegreeThreeSignedQuotientAdditiveNumerics.alpha_eq DegreeThreeSignedQuotientAdditiveNumerics.coldCoefficient_le DegreeThreeSignedQuotientAdditiveNumerics.cutoff DegreeThreeSignedQuotientAdditiveNumerics.delta DegreeThreeSignedQuotientAdditiveNumerics.eta DegreeThreeSignedQuotientAdditiveNumerics.eta_le DegreeThreeSignedQuotientAdditiveNumerics.mainCoefficient_le DegreeThreeSignedQuotientAdditiveNumerics.margin DegreeThreeSignedQuotientAdditiveNumerics.parameters DegreeThreeSignedQuotientAdditiveNumerics.source DegreeThreeSignedQuotientAdditiveNumerics.theta DegreeThreeSignedQuotientAdditiveNumerics.theta_le DegreeThreeSignedQuotientAdditiveNumerics.total_growth DegreeThreeSignedQuotientAdditiveNumerics.width_upper DegreeThreeSignedQuotientPairChart DegreeThreeSignedQuotientPairChart.pullbackGrowthPackage DegreeThreeSignedQuotientSourceData DegreeThreeSignedQuotientSourceData.source PreE7PrimitiveAffineExceptionalCellConsumerData PreE7PrimitiveAffineExceptionalCellConsumerData.consume PreE7PrimitiveAffineExceptionalCellConsumerData.residualSource PreE7PrimitiveAffineImprimitiveComponentSourceData PreE7PrimitiveAffineImprimitiveComponentSourceData.source boundedCompleteCharacterSource degreeFiveCharacterIntervalSource degreeFiveFourTranslationSource degreeFourCharacterIntervalSource degreeThreeEightTranslationSource degreeThreeFourBlockNonbinaryAdditiveNumerics degreeThreeFourBlockNonbinaryGrowthNumerics degreeThreeFourBlockNonbinaryGrowthPackage degreeThreeFourBlockNonbinarySource degreeThreeIdentitySignedQuotientSource prependSignedQuotientGrowth_exceptional prependSignedQuotientSummedSource topTranslationLayerSource translationLayerSource translationLayerSourceOver
variable {w : ℕ} {U : PreE7NonPairActionClass w}
  {basePoint : Fin w}
  (block : OriginalMinimalBlock
    (A := preE7NonPairAction w U) basePoint)
  (P : PrimitiveAffineProfile block.Component block.Fibre)
  [Nontrivial block.Fibre]
private theorem fourBlock_pairCoefficient_total_growth (b : ℕ) :
    (2 : ℝ) ^ (704 : ℝ) * (1 + b) ≤
      (2 : ℝ) ^
        (16 * (12 : ℝ) * Real.log (((b + 12 + 2 : ℕ) : ℝ)) ^ 2) := by
  have hmem : 12 ∈ Finset.Ico 3 (b + 12 + 1) := by
    simp only [Finset.mem_Ico]
    omega
  have hshift := shiftedNatPow_le_widthLogSquared 1 (b + 12) 12 hmem
  have hbsub : b + 12 - 12 = b := by omega
  have hpoly : (1 : ℝ) + b ≤
      (2 : ℝ) ^ (12 * Real.log (((b + 12 + 2 : ℕ) : ℝ)) ^ 2) := by
    simpa only [hbsub, pow_one, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
      one_mul] using! hshift
  let L : ℝ := Real.log (((b + 12 + 2 : ℕ) : ℝ))
  have hexpTwo : Real.exp (2 : ℝ) < 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1, Real.exp_one_lt_three]
  have harg : (9 : ℝ) < ((b + 12 + 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 9 < b + 12 + 2 by omega)
  have hlog : (2 : ℝ) ≤ L := by
    dsimp [L]
    exact ((Real.lt_log_iff_exp_lt (by positivity)).2
      (hexpTwo.trans harg)).le
  have hexponent : (704 : ℝ) + 12 * L ^ 2 ≤ 16 * 12 * L ^ 2 := by
    nlinarith [sq_nonneg (L - 2)]
  calc
    (2 : ℝ) ^ (704 : ℝ) * (1 + b) ≤
        (2 : ℝ) ^ (704 : ℝ) * (2 : ℝ) ^ (12 * L ^ 2) :=
      mul_le_mul_of_nonneg_left (by simpa only [L] using! hpoly) (by positivity)
    _ = (2 : ℝ) ^ ((704 : ℝ) + 12 * L ^ 2) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (2 : ℝ) ^ (16 * 12 * L ^ 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent
    _ = (2 : ℝ) ^
        (16 * (12 : ℝ) * Real.log (((b + 12 + 2 : ℕ) : ℝ)) ^ 2) := by
      rfl

private theorem logb_two_three_le_eight_fifths :
    Real.logb 2 3 ≤ (8 : ℝ) / 5 := by
  have hp : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ) := by norm_num
  have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < (3 : ℝ) ^ (5 : ℕ)) hp
  simp only [Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).2 (by
    simpa only [mul_comm] using! le_of_lt h)

/-- The common additive numerical record for every nonbinary four-pair
row after the actual ternary layer is prepended. -/
noncomputable def degreeThreeFourBlockNonbinaryAdditiveNumerics
    (hTraceyHalf : TraceyAffineHalfInducedModuleInput)
    (hTraceyLog : TraceyAffineInducedModuleInput)
    (hTraceyRefined : TraceyRefinedInducedModuleInput)
    (hTraceyPerm : TraceyPermutationGeneratorInput)
    (hgen : PermutationSubgroupGeneratorBound)
    (hZmud : ZmudFaithfulCharacterTupleInput)
    (lit : PreE7CharacterLiterature)
    (published : PublishedDegreeTwoFourPairClassification)
    (hr : Nat.card block.Fibre = 3)
    (hs : Nat.card block.Points = 4)
    (hcomponent : Nat.card block.Component = 6)
    (hnonbinary : ¬ IsPGroup 2
      (degreeThreeFourBlockPairChart block P hr hs hcomponent).action) :
    let H := translationLayerJointCapacity block P hTraceyHalf hTraceyLog
      hTraceyRefined hTraceyPerm
    let G := degreeThreeFourBlockNonbinaryGrowthPackage block P hZmud lit
      published hr hs hcomponent hnonbinary
    DegreeThreeSignedQuotientAdditiveNumerics block P H G := by
  let H := translationLayerJointCapacity block P hTraceyHalf hTraceyLog
    hTraceyRefined hTraceyPerm
  let G := degreeThreeFourBlockNonbinaryGrowthPackage block P hZmud lit
    published hr hs hcomponent hnonbinary
  let N := degreeThreeFourBlockNonbinaryGrowthNumerics block P hgen hZmud lit
    published hr hs hcomponent hnonbinary
  let tau : ℝ := Real.logb 2 (elementaryChart block P).p /
    (elementaryChart block P).p * H.capacity
  let eta : ℝ := 0
  let theta : ℝ := 7 / 9
  let delta : ℝ := paddedComparatorDelta preE7CharacterRho tau G.package.v w
  let cutoff : ℝ :=
    (paddedComparatorDegree preE7CharacterRho G.package.v w : ℝ) / 8 +
      delta / 2
  let alpha : ℝ := tau + cutoff
  have hpd := degreeThree_translation_prime_dim block P hr
  have hep : (elementaryChart block P).p = 3 := by
    simpa only [elementaryChart, localTranslationChart] using! hpd.1
  have hcap := degreeThree_translation_capacity_fourBlocks block P
    hTraceyHalf hTraceyLog hTraceyRefined hTraceyPerm hr hs
  have hrate0 : 0 ≤ Real.logb 2 3 / 3 := by
    exact div_nonneg (Real.logb_nonneg (by norm_num) (by norm_num)) (by norm_num)
  have htau0 : 0 ≤ tau := by
    dsimp [tau]
    exact mul_nonneg
      (div_nonneg (Real.logb_nonneg (by norm_num)
        (by exact_mod_cast (elementaryChart block P).p_prime.one_le))
        (by positivity)) H.capacity_nonneg
  have htau : tau ≤ (8 : ℝ) / 15 := by
    have hcost : Real.logb 2 3 / 3 * H.capacity ≤
        Real.logb 2 3 / 3 := by
      simpa only [mul_one] using! mul_le_mul_of_nonneg_left hcap hrate0
    have hepR : ((elementaryChart block P).p : ℝ) = 3 := by
      exact_mod_cast hep
    dsimp [tau]
    rw [hepR]
    exact hcost.trans (by
      have h := logb_two_three_le_eight_fifths
      linarith)
  have hw12 : w = 12 := by
    simpa only [hr, hs] using! width_eq block
  have hwR : (w : ℝ) = 12 := by exact_mod_cast hw12
  have heven : evenWidth w = 12 := by
    rw [hw12]
    norm_num [evenWidth, halfDegree]
  have hpad : paddedComparatorDegree preE7CharacterRho G.package.v w =
      G.package.v := by
    unfold paddedComparatorDegree
    apply max_eq_left
    rw [heven]
    norm_num [preE7CharacterRho]
  have hmargin : preE7CharacterRho * w ≤
      ((evenWidth w : ℝ) - G.package.v) / 8 - tau := by
    have hv : (G.package.v : ℝ) ≤ 6 := by
      exact_mod_cast N.degree_le_six
    rw [hwR, heven]
    norm_num [preE7CharacterRho]
    linarith
  have htail : tau + theta ≤ preE7CharacterWindow w := by
    have hhalf : halfDegree w = 6 := by
      rw [hw12]
      norm_num [halfDegree]
    rw [preE7CharacterWindow, hhalf, hwR]
    dsimp [theta]
    norm_num [preE7CharacterRho]
    linarith
  have hparams := preE7Padded_entryParameters_withTail
    (w := w) (v0 := G.package.v) (eta := tau) (theta := tau + theta)
    htau0 N.degree_two_le hmargin htail
  have hHcoeff := degreeThreeFourBlock_translationCoefficient_le_two_rpow
    block P hTraceyHalf hTraceyLog hTraceyRefined hTraceyPerm hr hs
  refine
    { D := fun b => (2 : ℝ) ^ (704 : ℝ) * (1 + b)
      T := fun b => (2 : ℝ) ^ (704 : ℝ) * (1 + b)
      eta := eta
      theta := theta
      delta := delta
      cutoff := cutoff
      alpha := alpha
      alpha_eq := by simp [alpha, eta, tau, H]
      D_nonneg := fun b => by positivity
      T_nonneg := fun b => by positivity
      T_le_D := fun _ => le_rfl
      eta_le := by simpa only [eta, N.eta_eq_zero] using! (show (0 : ℝ) ≤ 0 by norm_num)
      theta_le := N.theta_le
      mainCoefficient_le := ?_
      coldCoefficient_le := ?_
      width_upper := by omega
      parameters := ?_
      total_growth := ?_ }
  · intro b
    calc
      H.coefficient * G.package.envelope.mainCoefficient ≤
          (2 : ℝ) ^ (384 : ℝ) *
            ((2 : ℝ) ^ (320 : ℝ) * (1 + b)) :=
        mul_le_mul hHcoeff (N.main_le b)
          G.package.envelope.mainCoefficient_nonneg (by positivity)
      _ = ((2 : ℝ) ^ (384 : ℝ) * (2 : ℝ) ^ (320 : ℝ)) *
          (1 + b) := by ring
      _ = (2 : ℝ) ^ (704 : ℝ) * (1 + b) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
  · intro b
    calc
      H.coefficient * G.package.envelope.coldCoefficient b ≤
          (2 : ℝ) ^ (384 : ℝ) *
            ((2 : ℝ) ^ (320 : ℝ) * (1 + b)) :=
        mul_le_mul hHcoeff (N.cold_le b)
          (G.package.envelope.coldCoefficient_nonneg b) (by positivity)
      _ = ((2 : ℝ) ^ (384 : ℝ) * (2 : ℝ) ^ (320 : ℝ)) *
          (1 + b) := by ring
      _ = (2 : ℝ) ^ (704 : ℝ) * (1 + b) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
  · simpa only [delta, cutoff, alpha, eta, theta, tau, H, G, hpad,
      add_zero] using! hparams
  · intro b
    have h := fourBlock_pairCoefficient_total_growth b
    simpa only [hw12, Nat.add_comm b 12] using! h

/-- Final source for the nonbinary four-block exact-local-S3 cell. -/
noncomputable def degreeThreeFourBlockNonbinarySource
    (hTraceyHalf : TraceyAffineHalfInducedModuleInput)
    (hTraceyLog : TraceyAffineInducedModuleInput)
    (hTraceyRefined : TraceyRefinedInducedModuleInput)
    (hTraceyPerm : TraceyPermutationGeneratorInput)
    (hgen : PermutationSubgroupGeneratorBound)
    (hZmud : ZmudFaithfulCharacterTupleInput)
    (lit : PreE7CharacterLiterature)
    (published : PublishedDegreeTwoFourPairClassification)
    (hr : Nat.card block.Fibre = 3)
    (hs : Nat.card block.Points = 4)
    (hcomponent : Nat.card block.Component = 6)
    (hnonbinary : ¬ IsPGroup 2
      (degreeThreeFourBlockPairChart block P hr hs hcomponent).action) :
    PreE7RankTailSourceOrYonedaTopData w U := by
  let H := translationLayerJointCapacity block P hTraceyHalf hTraceyLog
    hTraceyRefined hTraceyPerm
  let G := degreeThreeFourBlockNonbinaryGrowthPackage block P hZmud lit
    published hr hs hcomponent hnonbinary
  exact DegreeThreeSignedQuotientAdditiveNumerics.source block P
    (degreeThreeFourBlockNonbinaryAdditiveNumerics block P hTraceyHalf
      hTraceyLog hTraceyRefined hTraceyPerm hgen hZmud lit published
      hr hs hcomponent hnonbinary)

end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
