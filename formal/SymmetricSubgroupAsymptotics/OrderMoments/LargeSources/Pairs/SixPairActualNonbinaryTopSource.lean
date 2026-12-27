
import SymmetricSubgroupAsymptotics.Pairs.SixPairActualNonbinaryTopSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Binary.BinaryKernelRankTailResidual
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Pairs.PairKernelOrderSums

/-!
# Weighted sources: `SixPairActualNonbinaryTopSource`

The weighted large residual sector needs the classification sources of `SixPairActualNonbinaryTopSource`
with their per-source envelopes. This file repeats the declarations of `SixPairActualNonbinaryTopSource`
that build those sources, over the weighted source types. Every other declaration is
used from `SixPairActualNonbinaryTopSource`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.SixPairActualNonbinaryTopSource
open _root_.SymmetricSubgroupAsymptotics.SixPairActualNonbinaryTopSource hiding data source
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding BinaryKernelRankTailResidual.Data BinaryKernelRankTailResidual.Data.cold BinaryKernelRankTailResidual.Data.cold_le BinaryKernelRankTailResidual.Data.cold_nonneg BinaryKernelRankTailResidual.Data.factorialPower BinaryKernelRankTailResidual.Data.finalSource BinaryKernelRankTailResidual.Data.hot BinaryKernelRankTailResidual.Data.hot_nonneg BinaryKernelRankTailResidual.Data.numericalMargin BinaryKernelRankTailResidual.Data.residualChoice BinaryKernelRankTailResidual.Data.source BinaryKernelRankTailResidual.Data.summed BinaryKernelRankTailResidual.Data.tail_gap BinaryKernelRankTailResidual.Data.theta BinaryKernelRankTailResidual.Data.width CertifiedFourPairCharacterModel CertifiedFourPairCharacterModel.quotientSummedPackage CertifiedFourPairCharacterModel.source CertifiedFourPairEasyModel CertifiedFourPairEasyModel.quotientSummedEnvelope CertifiedFourPairEasyModel.quotientSummedPackage CertifiedFourPairEasyModel.source DegreeSixSelfComparatorSource.source DegreeTwoSixPairRepresentativeSource PreE7AbstractS4Source PreE7AbstractS4Source.toRankTailOwnerSource PreE7CentralProductRankTailData PreE7CentralProductRankTailData.quotientSummedEnvelope PreE7CompleteCharacterIntervalNumerics PreE7CompleteCharacterIntervalNumerics.toRankTailSourceOrYonedaTop PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7DegreeEightCentralProductSource.rankTailOwnerSource PreE7DegreeSixCentralProductSource PreE7DegreeSixCentralProductSource.rankTailOwnerSource PreE7DegreeSixS3C2Source PreE7DegreeSixS3C2Source.source PreE7DegreeSixS3Source PreE7DegreeSixS3Source.source PreE7DegreeTwoPairQuotientGrowthPackage PreE7DegreeTwoPairQuotientGrowthPackage.comapEquiv PreE7DegreeTwoPairQuotientGrowthPackage.exceptionalGrowth PreE7DegreeTwoPairQuotientGrowthPackage.ofZero PreE7DegreeTwoPairQuotientGrowthPackage.package PreE7DegreeTwoPairQuotientSummedEnvelope PreE7DegreeTwoPairQuotientSummedEnvelope.R PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.comapEquiv PreE7DegreeTwoPairQuotientSummedEnvelope.eta PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.finiteR PreE7DegreeTwoPairQuotientSummedEnvelope.groupR PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.summed PreE7DegreeTwoPairQuotientSummedEnvelope.theta PreE7DegreeTwoPairQuotientSummedPackage PreE7DegreeTwoPairQuotientSummedPackage.action PreE7DegreeTwoPairQuotientSummedPackage.action_injective PreE7DegreeTwoPairQuotientSummedPackage.comapEquiv PreE7DegreeTwoPairQuotientSummedPackage.envelope PreE7DegreeTwoPairQuotientSummedPackage.v PreE7DegreeTwoPairSummedSource PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_le_D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.delta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.eta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.parameters PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.summed PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.theta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.NumericalMargin PreE7DegreeTwoPairSummedSource.NumericalMargin.D PreE7DegreeTwoPairSummedSource.NumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.NumericalMargin.combinedEta PreE7DegreeTwoPairSummedSource.NumericalMargin.combined_summed PreE7DegreeTwoPairSummedSource.NumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.NumericalMargin.delta PreE7DegreeTwoPairSummedSource.NumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.NumericalMargin.parameters PreE7DegreeTwoPairSummedSource.NumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.NumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.R PreE7DegreeTwoPairSummedSource.action PreE7DegreeTwoPairSummedSource.action_injective PreE7DegreeTwoPairSummedSource.coldCoefficient PreE7DegreeTwoPairSummedSource.eta PreE7DegreeTwoPairSummedSource.exceptionalRaw PreE7DegreeTwoPairSummedSource.exceptionalScalar PreE7DegreeTwoPairSummedSource.finiteR PreE7DegreeTwoPairSummedSource.groupR PreE7DegreeTwoPairSummedSource.mainCoefficient PreE7DegreeTwoPairSummedSource.summed PreE7DegreeTwoPairSummedSource.theta PreE7DegreeTwoPairSummedSource.toResidualChoice PreE7DegreeTwoPairSummedSource.toResidualChoiceAdditive PreE7DegreeTwoPairSummedSource.v PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SelfComparatorSource PreE7SelfComparatorSource.toRankTailSourceOrYonedaTop PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PreE7SmallAdditiveData.quotientSummedEnvelope PreE7UniformQuotientTailSourceData PreE7UniformQuotientTailSourceData.toRankTailSourceOrYonedaTop PreE7Y1ActionCertificate.quotientSummedEnvelope PrimitiveAffineCyclicSource.toRankTailOwnerSource PrimitiveAffineDegreeNineCentralSource.toRankTailOwnerSource PrimitiveAffineDegreeSixOddIndexTailSource.source PrimitiveAffineDegreeTwentyFiveCentralSource.toRankTailOwnerSource PrimitiveAffineDimensionOrderTailSource.toRankTailOwnerSource PrimitiveAffineImprimitiveBlockTransfer.ComponentSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoEightPairRepresentativeSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoEightPairResidualSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoGeneralSourceResidualAssembly.sixPairSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoGeneralSourceResidualAssembly.source_of_endpoints PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoPairRepresentativeSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoSixteenPairRepresentativeSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoSixteenPairResidualSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoTwelvePairRepresentativeSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoTwelvePairResidualSource PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData.consume PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData.residualSource PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData.source PrimitiveAffineImprimitiveBlockTransfer.boundedCompleteCharacterSource PrimitiveAffineImprimitiveBlockTransfer.degreeFiveCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeFiveFourTranslationSource PrimitiveAffineImprimitiveBlockTransfer.degreeFiveResidualCharacterSource PrimitiveAffineImprimitiveBlockTransfer.degreeFourCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeNineResidualCharacterSource PrimitiveAffineImprimitiveBlockTransfer.degreeNineWholeCoreCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeThreeEightTranslationSource PrimitiveAffineImprimitiveBlockTransfer.degreeTwoEightPairResidualSource_of_representative PrimitiveAffineImprimitiveBlockTransfer.degreeTwoSixteenPairResidualSource_of_representative PrimitiveAffineImprimitiveBlockTransfer.degreeTwoSmallPairSource_of_representative PrimitiveAffineImprimitiveBlockTransfer.degreeTwoTwelvePairResidualSource_of_representative PrimitiveAffineImprimitiveBlockTransfer.topTranslationLayerSource PrimitiveAffineImprimitiveBlockTransfer.translationLayerSource PrimitiveAffineMediumOddSource.primitiveAffineMediumOdd_rankTailOwnerSourceData PrimitiveAffineMediumOddSource.source121 PrimitiveAffineMediumOddSource.source125 PrimitiveAffineMediumOddSource.source169 PrimitiveAffineMediumOddSource.source243 PrimitiveAffineMediumOddSource.source289 PrimitiveAffineNonsolubleSource.rankTailOwnerSourceDataOfMargin PrimitiveAffineOrderTailSource.toRankTailOwnerSource PrimitiveAffinePrimeDegreeSource.cyclicOwner PrimitiveAffineResidualDegreeSource PrimitiveAffineSolubleOddOrderSource.toRankTailOwnerSource PrimitiveAffineSolubleSource.toRankTailOwnerSource PublishedDegreeTwoFourPairRow PublishedDegreeTwoFourPairRow.quotientSummedPackage PublishedDegreeTwoFourPairRow.source PublishedDegreeTwoThreePairModel PublishedDegreeTwoThreePairModel.source PublishedFourPairCentralModel PublishedFourPairCentralModel.quotientSummedEnvelope PublishedFourPairCentralModel.quotientSummedPackage PublishedFourPairCentralModel.source PublishedThreePairCentralModel PublishedThreePairCentralModel.rankTailSource PublishedThreePairEasyModel PublishedThreePairEasyModel.source RelativeCompleteSourceEnvelope.toRankTailSourceOrYonedaTopOfMargin degreeTwoFourPairLiteralPackage degreeTwoFourPairRepresentativePackage degreeTwoFourPairSource degreeTwoThreePairRepresentativeSource degreeTwoThreePairSource_of_representative preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop primitiveAffineEvenSoluble_rankTailOwnerSourceData primitiveAffineLarge_rankTailOwnerSourceData primitiveAffinePrimeDegree_rankTailOwnerSourceData primitiveAffineSolubleSmallCentral_rankTailOwnerSourceData
open _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu
variable (p : PreE7PairActionClass 6)
  [MulAction.IsPretransitive (preE7PairAction 6 p) (Fin 12)]
  (F : BinaryPairFrame (preE7PairAction 6 p) (Fin 6))
  (hsocle : ∀ (M : Subgroup F.top.range) [M.Normal],
    ¬IsPGroup 2 (F.top.range ⧸ M) → SocleNormalGeneratorBound (F.top.range ⧸ M) 1)
  (hZmud : ZmudFaithfulCharacterTupleInput) (lit : PreE7CharacterLiterature)
def data : BinaryKernelRankTailResidual.Data 12 (preE7SixPairNonPairAction p) where
  cold := (2 : ℝ)^(490 : ℕ)
  theta := 43/30
  hot := (2 : ℝ)^(256 : ℕ)
  factorialPower := 736
  cold_nonneg := by positivity
  hot_nonneg := by positivity
  cold_le := pow_le_pow_right₀ (by norm_num : (1 : ℝ)≤2) (by decide : 490≤512)
  width := Or.inl rfl
  tail_gap := by norm_num [halfDegree,preE7CharacterRho]
  summed := by
    intro b P
    let G := preE7PairAction 6 p
    let Ax := {N : Subgroup G // N.Normal}
    have hU : Nat.card G≤2^16 :=
      SixPairActualNonbinaryTopQuotientSum.original_order_le F
    have hn : (Nat.card Ax : ℝ)≤(2 : ℝ)^(256 : ℕ) := by
      exact_mod_cast normalSubgroup_card_le_two_pow_sq 16 hU
    have hN (N : Ax) :
        (∑ J : Subgroup (Equiv.Perm (Fin b)),(Nat.card (GroupEpimorphism J (G ⧸ N.val)) : ℝ))≤
        BinaryKernelRankTailNumerics.raw 1 736 b+
          (subgroupCount b : ℝ)*((2 : ℝ)^(234 : ℕ)*(2 : ℝ)^((43/30 : ℝ)*(b : ℝ))) :=
      SixPairActualNonbinaryTopQuotientSum.quotient_sum_le F hsocle hZmud lit N.val b
    have hphysical :
        (∑ J : Subgroup (Equiv.Perm (Fin b)),fusionCompleteSourceSum G P J)≤
        ∑ J : Subgroup (Equiv.Perm (Fin b)),completeQuotientWeight (R := G) J := by
      apply Finset.sum_le_sum
      intro J _
      unfold fusionCompleteSourceSum completeQuotientWeight completeQuotientCount
      rw [Nat.cast_sum]
      convert Finset.sum_le_sum (s := Finset.univ) (fun N _ =>
        fusionSurvivingEpiCount_le_groupEpimorphism_card G P N J)
    have he :
        (∑ J : Subgroup (Equiv.Perm (Fin b)),completeQuotientWeight (R := G) J)=
        ∑ N : Ax,∑ J : Subgroup (Equiv.Perm (Fin b)),
          (Nat.card (GroupEpimorphism J (G ⧸ N.val)) : ℝ) := by
      unfold completeQuotientWeight completeQuotientCount
      simp only [Nat.cast_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr (by ext N; simp)
      intro N _
      rfl
    have htotal :
        (∑ N : Ax,∑ J : Subgroup (Equiv.Perm (Fin b)),
          (Nat.card (GroupEpimorphism J (G ⧸ N.val)) : ℝ))≤
        (Nat.card Ax : ℝ)*(BinaryKernelRankTailNumerics.raw 1 736 b+
          (subgroupCount b : ℝ)*((2 : ℝ)^(234 : ℕ)*(2 : ℝ)^((43/30 : ℝ)*(b : ℝ)))) := by
      calc
        _ ≤ ∑ _N : Ax,(BinaryKernelRankTailNumerics.raw 1 736 b+
            (subgroupCount b : ℝ)*((2 : ℝ)^(234 : ℕ)*(2 : ℝ)^((43/30 : ℝ)*(b : ℝ)))) :=
          Finset.sum_le_sum (fun N _ => hN N)
        _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_eq_nat_card]
    apply hphysical.trans
    rw [he]
    apply htotal.trans
    calc
      _ ≤ (2 : ℝ)^(256 : ℕ)*(BinaryKernelRankTailNumerics.raw 1 736 b+
          (subgroupCount b : ℝ)*((2 : ℝ)^(234 : ℕ)*(2 : ℝ)^((43/30 : ℝ)*(b : ℝ)))) :=
        mul_le_mul_of_nonneg_right hn (by unfold BinaryKernelRankTailNumerics.raw; positivity)
      _ = _ := by
        unfold BinaryKernelRankTailNumerics.raw
        rw [show (490 : ℕ)=256+234 by decide,pow_add]
        ring
  weightedSummed := by
    intro b P W
    refine (Finset.sum_le_sum (fun J _ => mul_le_mul_of_nonneg_left
      (_root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.PairKernelOrderSums.fusionCompleteSourceSum_le_completeQuotientWeight
        (preE7PairAction 6 p) P J)
      (W.weight_nonneg J))).trans ?_
    exact _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.PairKernelOrderSums.sixPair_complete_order_sum_le
      F hsocle hZmud lit b W

/-- Complete source with a proved actual-top socle-one property. -/
def source : PreE7RankTailSourceOrYonedaTopData 12 (preE7SixPairNonPairAction p) :=
  (data p F hsocle hZmud lit).finalSource

end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.SixPairActualNonbinaryTopSource
