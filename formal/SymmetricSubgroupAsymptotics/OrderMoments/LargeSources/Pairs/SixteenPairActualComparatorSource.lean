
import SymmetricSubgroupAsymptotics.Pairs.SixteenPairActualComparatorSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairSummedSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoResidualAssembly
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Binary.Pair.BinaryPairCompleteMomentLift
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Binary.BinaryRankTailOrderExceptional

/-!
# The weighted sixteen-pair source

The weighted form of `SixteenPairActualComparatorSource.source`. The complete moment of the
original action is weighted through `BinaryPairCompleteMomentLift.complete_orderMoment_le`
(`order_moment_bound`). The hot rank tail gains the factor `(b!)^s`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.SixteenPairActualComparatorSource
open _root_.SymmetricSubgroupAsymptotics.SixteenPairActualComparatorSource hiding data numericalMargin source
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding BinaryKernelRankTailResidual.Data BinaryKernelRankTailResidual.Data.cold BinaryKernelRankTailResidual.Data.cold_le BinaryKernelRankTailResidual.Data.cold_nonneg BinaryKernelRankTailResidual.Data.factorialPower BinaryKernelRankTailResidual.Data.finalSource BinaryKernelRankTailResidual.Data.hot BinaryKernelRankTailResidual.Data.hot_nonneg BinaryKernelRankTailResidual.Data.numericalMargin BinaryKernelRankTailResidual.Data.residualChoice BinaryKernelRankTailResidual.Data.source BinaryKernelRankTailResidual.Data.summed BinaryKernelRankTailResidual.Data.tail_gap BinaryKernelRankTailResidual.Data.theta BinaryKernelRankTailResidual.Data.width CertifiedFourPairCharacterModel CertifiedFourPairCharacterModel.quotientSummedPackage CertifiedFourPairCharacterModel.source CertifiedFourPairEasyModel CertifiedFourPairEasyModel.quotientSummedEnvelope CertifiedFourPairEasyModel.quotientSummedPackage CertifiedFourPairEasyModel.source DegreeSixSelfComparatorSource.source DegreeTwoSixPairRepresentativeSource PreE7AbstractS4Source PreE7AbstractS4Source.toRankTailOwnerSource PreE7CentralProductRankTailData PreE7CentralProductRankTailData.quotientSummedEnvelope PreE7CompleteCharacterIntervalNumerics PreE7CompleteCharacterIntervalNumerics.toRankTailSourceOrYonedaTop PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7DegreeEightCentralProductSource.rankTailOwnerSource PreE7DegreeSixCentralProductSource PreE7DegreeSixCentralProductSource.rankTailOwnerSource PreE7DegreeSixS3C2Source PreE7DegreeSixS3C2Source.source PreE7DegreeSixS3Source PreE7DegreeSixS3Source.source PreE7DegreeTwoPairQuotientGrowthPackage PreE7DegreeTwoPairQuotientGrowthPackage.comapEquiv PreE7DegreeTwoPairQuotientGrowthPackage.exceptionalGrowth PreE7DegreeTwoPairQuotientGrowthPackage.ofZero PreE7DegreeTwoPairQuotientGrowthPackage.package PreE7DegreeTwoPairQuotientSummedEnvelope PreE7DegreeTwoPairQuotientSummedEnvelope.R PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.comapEquiv PreE7DegreeTwoPairQuotientSummedEnvelope.eta PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.finiteR PreE7DegreeTwoPairQuotientSummedEnvelope.groupR PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.summed PreE7DegreeTwoPairQuotientSummedEnvelope.theta PreE7DegreeTwoPairQuotientSummedPackage PreE7DegreeTwoPairQuotientSummedPackage.action PreE7DegreeTwoPairQuotientSummedPackage.action_injective PreE7DegreeTwoPairQuotientSummedPackage.comapEquiv PreE7DegreeTwoPairQuotientSummedPackage.envelope PreE7DegreeTwoPairQuotientSummedPackage.v PreE7DegreeTwoPairSummedSource PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_le_D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.delta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.eta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.parameters PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.summed PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.theta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.NumericalMargin PreE7DegreeTwoPairSummedSource.NumericalMargin.D PreE7DegreeTwoPairSummedSource.NumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.NumericalMargin.combinedEta PreE7DegreeTwoPairSummedSource.NumericalMargin.combined_summed PreE7DegreeTwoPairSummedSource.NumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.NumericalMargin.delta PreE7DegreeTwoPairSummedSource.NumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.NumericalMargin.parameters PreE7DegreeTwoPairSummedSource.NumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.NumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.R PreE7DegreeTwoPairSummedSource.action PreE7DegreeTwoPairSummedSource.action_injective PreE7DegreeTwoPairSummedSource.coldCoefficient PreE7DegreeTwoPairSummedSource.eta PreE7DegreeTwoPairSummedSource.exceptionalRaw PreE7DegreeTwoPairSummedSource.exceptionalScalar PreE7DegreeTwoPairSummedSource.finiteR PreE7DegreeTwoPairSummedSource.groupR PreE7DegreeTwoPairSummedSource.mainCoefficient PreE7DegreeTwoPairSummedSource.summed PreE7DegreeTwoPairSummedSource.theta PreE7DegreeTwoPairSummedSource.toResidualChoice PreE7DegreeTwoPairSummedSource.toResidualChoiceAdditive PreE7DegreeTwoPairSummedSource.v PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SelfComparatorSource PreE7SelfComparatorSource.toRankTailSourceOrYonedaTop PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleMarginData PreE7SemisimpleMarginData.toRankTailOwnerSource PreE7SmallAdditiveData PreE7SmallAdditiveData.quotientSummedEnvelope PreE7UniformQuotientTailSourceData PreE7UniformQuotientTailSourceData.toRankTailSourceOrYonedaTop PreE7Y1ActionCertificate.quotientSummedEnvelope PrimitiveAffineCyclicSource.toRankTailOwnerSource PrimitiveAffineDegreeNineCentralSource.toRankTailOwnerSource PrimitiveAffineDegreeSixOddIndexTailSource.source PrimitiveAffineDegreeTwentyFiveCentralSource.toRankTailOwnerSource PrimitiveAffineDimensionOrderTailSource.toRankTailOwnerSource PrimitiveAffineImprimitiveBlockTransfer.ComponentSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoEightPairRepresentativeSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoEightPairResidualSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoGeneralSourceResidualAssembly.sixPairSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoGeneralSourceResidualAssembly.source_of_endpoints PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoPairRepresentativeSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoSixteenPairRepresentativeSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoSixteenPairResidualSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoTwelvePairRepresentativeSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoTwelvePairResidualSource PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData.consume PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData.residualSource PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData.source PrimitiveAffineImprimitiveBlockTransfer.boundedCompleteCharacterSource PrimitiveAffineImprimitiveBlockTransfer.degreeFiveCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeFiveFourTranslationSource PrimitiveAffineImprimitiveBlockTransfer.degreeFiveResidualCharacterSource PrimitiveAffineImprimitiveBlockTransfer.degreeFourCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeNineResidualCharacterSource PrimitiveAffineImprimitiveBlockTransfer.degreeNineWholeCoreCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeThreeEightTranslationSource PrimitiveAffineImprimitiveBlockTransfer.degreeTwoEightPairResidualSource_of_representative PrimitiveAffineImprimitiveBlockTransfer.degreeTwoSixteenPairResidualSource_of_representative PrimitiveAffineImprimitiveBlockTransfer.degreeTwoSmallPairSource_of_representative PrimitiveAffineImprimitiveBlockTransfer.degreeTwoTwelvePairResidualSource_of_representative PrimitiveAffineImprimitiveBlockTransfer.topTranslationLayerSource PrimitiveAffineImprimitiveBlockTransfer.translationLayerSource PrimitiveAffineMediumOddSource.primitiveAffineMediumOdd_rankTailOwnerSourceData PrimitiveAffineMediumOddSource.source121 PrimitiveAffineMediumOddSource.source125 PrimitiveAffineMediumOddSource.source169 PrimitiveAffineMediumOddSource.source243 PrimitiveAffineMediumOddSource.source289 PrimitiveAffineNonsolubleSource.rankTailOwnerSourceDataOfMargin PrimitiveAffineOrderTailSource.toRankTailOwnerSource PrimitiveAffinePrimeDegreeSource.cyclicOwner PrimitiveAffineResidualDegreeSource PrimitiveAffineSolubleOddOrderSource.toRankTailOwnerSource PrimitiveAffineSolubleSource.toRankTailOwnerSource PublishedDegreeTwoFourPairRow PublishedDegreeTwoFourPairRow.quotientSummedPackage PublishedDegreeTwoFourPairRow.source PublishedDegreeTwoThreePairModel PublishedDegreeTwoThreePairModel.source PublishedFourPairCentralModel PublishedFourPairCentralModel.quotientSummedEnvelope PublishedFourPairCentralModel.quotientSummedPackage PublishedFourPairCentralModel.source PublishedThreePairCentralModel PublishedThreePairCentralModel.rankTailSource PublishedThreePairEasyModel PublishedThreePairEasyModel.source RelativeCompleteSourceEnvelope.toRankTailSourceOrYonedaTopOfMargin actualSixteenPairRepresentativeSource degreeTwoFourPairLiteralPackage degreeTwoFourPairRepresentativePackage degreeTwoFourPairSource degreeTwoThreePairRepresentativeSource degreeTwoThreePairSource_of_representative preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop primitiveAffineEvenSoluble_rankTailOwnerSourceData primitiveAffineLarge_rankTailOwnerSourceData primitiveAffinePrimeDegree_rankTailOwnerSourceData primitiveAffineSolubleSmallCentral_rankTailOwnerSourceData
open _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.PrimitiveSocleRawStructure
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer hiding ComponentSource DegreeTwoEightPairRepresentativeSource DegreeTwoEightPairResidualSource DegreeTwoGeneralSourceResidualAssembly.sixPairSource DegreeTwoGeneralSourceResidualAssembly.source_of_endpoints DegreeTwoPairRepresentativeSource DegreeTwoSixteenPairRepresentativeSource DegreeTwoSixteenPairResidualSource DegreeTwoTwelvePairRepresentativeSource DegreeTwoTwelvePairResidualSource PreE7PrimitiveAffineExceptionalCellConsumerData PreE7PrimitiveAffineExceptionalCellConsumerData.consume PreE7PrimitiveAffineExceptionalCellConsumerData.residualSource PreE7PrimitiveAffineImprimitiveComponentSourceData PreE7PrimitiveAffineImprimitiveComponentSourceData.source boundedCompleteCharacterSource degreeFiveCharacterIntervalSource degreeFiveFourTranslationSource degreeFiveResidualCharacterSource degreeFourCharacterIntervalSource degreeNineResidualCharacterSource degreeNineWholeCoreCharacterIntervalSource degreeThreeEightTranslationSource degreeTwoEightPairResidualSource_of_representative degreeTwoSixteenPairResidualSource_of_representative degreeTwoSmallPairSource_of_representative degreeTwoTwelvePairResidualSource_of_representative topTranslationLayerSource translationLayerSource
open _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
variable (p : PreE7PairActionClass 16)
    (F : BinaryPairFrame (preE7PairAction 16 p) (Fin 16))

    (hMN : McIverNeumannPermutationGeneratorBound)
include F in
private theorem original_order_le (ht : Nat.card F.top.range ≤ 2^45) :
    Nat.card (preE7PairAction 16 p) ≤ 2^61 := by
  have hk : Nat.card F.kernelSpace ≤ 2^16 := by
    have hh := Nat.card_le_card_of_injective
      (Subtype.val : F.kernelSpace → (Fin 16 → ZMod 2)) Subtype.val_injective
    have hf : Nat.card (Fin 16 → ZMod 2)=2^16 := by
      rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := ZMod 2),ZMod.card]
    rwa [hf] at hh
  rw [←F.kernelSpace_card_mul_top]
  exact (Nat.mul_le_mul hk ht).trans_eq (by rw [←pow_add])

include hMN in
private theorem moment_bound (b : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),completeQuotientWeight (R := preE7PairAction 16 p) J) ≤
      BinaryKernelRankTailNumerics.raw ((2 : ℝ)^(976 : ℕ)) 35184372088893 b+
        ((2 : ℝ)^(3721 : ℕ)*(2 : ℝ)^((153/100 : ℝ)*b))*
          ∑ J : Subgroup (Equiv.Perm (Fin b)),completeQuotientWeight (R := F.top.range) J := by
  letI : MulAction.IsPretransitive F.top.range (Fin 16) := F.top_pretransitive
  have ht : Nat.card F.top.range ≤ 2^45 := by
    have hh := Nat.card_le_card_of_injective F.top.range.subtype Subtype.val_injective
    have hc : Nat.card (Equiv.Perm (Fin 16))=Nat.factorial 16 := by
      simp only [Nat.card_perm,Nat.card_fin]
    exact (hh.trans_eq hc).trans (by norm_num)
  have hU : Nat.card (preE7PairAction 16 p) ≤ 2^61 :=
    original_order_le p F ht
  have hN : (Nat.card {N : Subgroup (preE7PairAction 16 p) // N.Normal} : ℝ) ≤
      (2 : ℝ)^(976 : ℕ) := by
    exact_mod_cast permutation_normalSubgroup_card_le hMN (by decide) (preE7PairAction 16 p) 61 hU
  have hh := BinaryPairCompleteMomentLift.complete_moment_le F
    natural_uniform 61 45 hU ht b
  norm_num only [Nat.reduceMul,Nat.reducePow,Nat.reduceAdd,Nat.cast_ofNat] at hh
  apply hh.trans
  calc
    _ ≤ (2 : ℝ)^(976 : ℕ)*(BinaryKernelRankTailNumerics.raw 1 35184372088893 b+
        ((2 : ℝ)^(2745 : ℕ)*(2 : ℝ)^((153/100 : ℝ)*b))*
          ∑ J : Subgroup (Equiv.Perm (Fin b)),completeQuotientWeight (R := F.top.range) J) := by
      apply mul_le_mul_of_nonneg_right hN
      have hz : 0 ≤ ∑ J : Subgroup (Equiv.Perm (Fin b)),completeQuotientWeight (R := F.top.range) J :=
        Finset.sum_nonneg (fun J _ => completeQuotientWeight_nonneg J)
      have hraw : 0 ≤ BinaryKernelRankTailNumerics.raw 1 35184372088893 b := by
        unfold BinaryKernelRankTailNumerics.raw
        exact mul_nonneg
          (mul_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _))
          (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
      exact add_nonneg hraw
        (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
          (Real.rpow_nonneg (by norm_num) _)) hz)
    _ = _ := by
      unfold BinaryKernelRankTailNumerics.raw
      rw [show (3721 : ℕ)=976+2745 by decide,pow_add]
      ring

include hMN in
/-- The weighted form of `moment_bound`. -/
private theorem order_moment_bound (b : ℕ) (W : SourceWeight b) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * completeQuotientWeight (R := preE7PairAction 16 p) J) ≤
      W.bound * BinaryKernelRankTailNumerics.raw ((2 : ℝ)^(976 : ℕ)) 35184372088893 b+
        ((2 : ℝ)^(3721 : ℕ)*(2 : ℝ)^((153/100 : ℝ)*b))*
          ∑ J : Subgroup (Equiv.Perm (Fin b)),
            W.weight J * completeQuotientWeight (R := F.top.range) J := by
  letI : MulAction.IsPretransitive F.top.range (Fin 16) := F.top_pretransitive
  have ht : Nat.card F.top.range ≤ 2^45 := by
    have hh := Nat.card_le_card_of_injective F.top.range.subtype Subtype.val_injective
    have hc : Nat.card (Equiv.Perm (Fin 16))=Nat.factorial 16 := by
      simp only [Nat.card_perm,Nat.card_fin]
    exact (hh.trans_eq hc).trans (by norm_num)
  have hU : Nat.card (preE7PairAction 16 p) ≤ 2^61 :=
    original_order_le p F ht
  have hN : (Nat.card {N : Subgroup (preE7PairAction 16 p) // N.Normal} : ℝ) ≤
      (2 : ℝ)^(976 : ℕ) := by
    exact_mod_cast permutation_normalSubgroup_card_le hMN (by decide) (preE7PairAction 16 p) 61 hU
  have hh := BinaryPairCompleteMomentLift.complete_orderMoment_le F
    natural_uniform 61 45 hU ht b W
  norm_num only [Nat.reduceMul,Nat.reducePow,Nat.reduceAdd,Nat.cast_ofNat] at hh
  apply hh.trans
  have hz : 0 ≤ ∑ J : Subgroup (Equiv.Perm (Fin b)),
      W.weight J * completeQuotientWeight (R := F.top.range) J :=
    Finset.sum_nonneg (fun J _ => mul_nonneg (W.weight_nonneg J) (completeQuotientWeight_nonneg J))
  have hraw : 0 ≤ BinaryKernelRankTailNumerics.raw 1 35184372088893 b := by
    unfold BinaryKernelRankTailNumerics.raw
    positivity
  calc
    _ ≤ (2 : ℝ)^(976 : ℕ)*(W.bound * BinaryKernelRankTailNumerics.raw 1 35184372088893 b+
        ((2 : ℝ)^(2745 : ℕ)*(2 : ℝ)^((153/100 : ℝ)*b))*
          ∑ J : Subgroup (Equiv.Perm (Fin b)),
            W.weight J * completeQuotientWeight (R := F.top.range) J) := by
      apply mul_le_mul_of_nonneg_right hN
      exact add_nonneg (mul_nonneg W.bound_nonneg hraw) (mul_nonneg (by positivity) hz)
    _ = _ := by
      unfold BinaryKernelRankTailNumerics.raw
      rw [show (3721 : ℕ)=976+2745 by decide,pow_add]
      ring

include hMN in
/-- A complete raw source for the SAME original32-point pair action. -/
def data : PreE7DegreeTwoPairSummedSource 32
    (preE7SmallPairNonPairAction 16 (by decide) p) where
  R := F.top.range
  v := 16
  action := F.top.range.subtype
  action_injective := Subtype.val_injective
  mainCoefficient := (2 : ℝ)^(3721 : ℕ)
  coldCoefficient := fun _ => 0
  eta := 153/100
  theta := 0
  mainCoefficient_nonneg := by positivity
  coldCoefficient_nonneg := fun _ => le_rfl
  exceptionalRaw := BinaryKernelRankTailNumerics.raw ((2 : ℝ)^(976 : ℕ)) 35184372088893
  exceptionalRaw_nonneg := by
    intro b
    unfold BinaryKernelRankTailNumerics.raw
    exact mul_nonneg
      (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (Nat.cast_nonneg _) _))
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
  summed := by
    intro b P
    have hphysical :
        (∑ J : Subgroup (Equiv.Perm (Fin b)),fusionCompleteSourceSum (preE7PairAction 16 p) P J) ≤
        ∑ J : Subgroup (Equiv.Perm (Fin b)),completeQuotientWeight (R := preE7PairAction 16 p) J := by
      apply Finset.sum_le_sum
      intro J _
      unfold fusionCompleteSourceSum completeQuotientWeight completeQuotientCount
      rw [Nat.cast_sum]
      convert Finset.sum_le_sum (s := Finset.univ) (fun N _ =>
        fusionSurvivingEpiCount_le_groupEpimorphism_card (preE7PairAction 16 p) P N J)
    apply hphysical.trans
    apply (moment_bound p F hMN b).trans_eq
    simp only [zero_mul,add_zero,←Finset.mul_sum]
    ring
  weightedSummed := by
    intro b P W
    have hphysical :
        (∑ J : Subgroup (Equiv.Perm (Fin b)),
          W.weight J * fusionCompleteSourceSum (preE7PairAction 16 p) P J) ≤
        ∑ J : Subgroup (Equiv.Perm (Fin b)),
          W.weight J * completeQuotientWeight (R := preE7PairAction 16 p) J := by
      apply Finset.sum_le_sum
      intro J _
      apply mul_le_mul_of_nonneg_left _ (W.weight_nonneg J)
      unfold fusionCompleteSourceSum completeQuotientWeight completeQuotientCount
      rw [Nat.cast_sum]
      convert Finset.sum_le_sum (s := Finset.univ) (fun N _ =>
        fusionSurvivingEpiCount_le_groupEpimorphism_card (preE7PairAction 16 p) P N J)
    apply hphysical.trans
    apply (order_moment_bound p F hMN b W).trans_eq
    have hmul : (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
        (((2 : ℝ)^(3721 : ℕ)*(2 : ℝ)^((153/100 : ℝ)*b)) * completeQuotientWeight (R := F.top.range) J +
          0 * (2 : ℝ) ^ ((0 : ℝ) * b))) =
        ((2 : ℝ)^(3721 : ℕ)*(2 : ℝ)^((153/100 : ℝ)*b)) * ∑ J : Subgroup (Equiv.Perm (Fin b)),
          W.weight J * completeQuotientWeight (R := F.top.range) J := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun J _ => by ring
    change _ = (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
        (((2 : ℝ)^(3721 : ℕ)*(2 : ℝ)^((153/100 : ℝ)*b)) * completeQuotientWeight (R := F.top.range) J +
          0 * (2 : ℝ) ^ ((0 : ℝ) * b))) +
      W.bound * BinaryKernelRankTailNumerics.raw ((2 : ℝ)^(976 : ℕ)) 35184372088893 b
    rw [hmul]
    ring

/-- All entry parameters are literal rational inequalities. -/
private theorem parameters : PreE7CharacterEntryParameters preE7CharacterRho 32 16
    (153/100) (1/100) (401/200) (707/200) 0 := by
  constructor <;> norm_num [preE7CharacterRho,halfDegree]

/-- The existing width32 menu pays the fixed normal-axis and top-generator
coefficient; the actual comparator is not replaced by its order. -/
def numericalMargin : (data p F hMN).NumericalMargin where
  D := fun _ => (2 : ℝ)^(3721 : ℕ)
  combinedEta := 153/100
  delta := 1/100
  cutoff := 401/200
  alpha := 707/200
  alpha_eq := by norm_num
  D_nonneg := fun _ => by positivity
  width_upper := by decide
  parameters := parameters
  total_growth := by
    intro b
    have hh := WidthThirtyTwoBinaryRankTailResidual.two_rpow_fiveThousand_le_menuMass
      (w := 32) rfl b
    rw [Real.rpow_natCast] at hh
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 3721 ≤ 5000)).trans hh
  combined_summed := by
    intro b P
    exact (data p F hMN).summed b P
  exceptional := by
    intro hc
    have ha : (1 : ℝ) ≤ Nat.card (Subgroup.normalizer
        (preE7PairAction 16 p : Set (Equiv.Perm (Fin 32)))) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.card_pos (α := Subgroup.normalizer
        (preE7PairAction 16 p : Set (Equiv.Perm (Fin 32)))))
    have heq : (data p F hMN).exceptionalScalar =
        BinaryKernelRankTailNumerics.pointed 16
          (Nat.card (Subgroup.normalizer
            (preE7PairAction 16 p : Set (Equiv.Perm (Fin 32)))) : ℝ)
          ((2 : ℝ)^(976 : ℕ)) 35184372088893 := by
      funext b
      rfl
    rw [heq]
    exact BinaryKernelRankTailNumerics.exponentialBound hc 16 35184372088893
      (by decide) _ _ ha (by positivity)
  combined_weightedSummed := by
    intro b P W
    exact (data p F hMN).weightedSummed b P W
  rawExceptional := fun hc t =>
    binaryRankTail_rawExceptional (data p F hMN) 16 35184372088893 _ rfl (by decide)
      (by positivity) rfl hc t

include hMN in
/-- The only input is the McIver--Neumann bound already retained by T1;
no action classification or structural locator is a premise. -/
def source : PreE7RankTailSourceOrYonedaTopData 32
    (preE7SmallPairNonPairAction 16 (by decide) p) :=
  .inr (.inr ((data p F hMN).toResidualChoice (numericalMargin p F hMN)))

end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.SixteenPairActualComparatorSource
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding BinaryKernelRankTailResidual.Data BinaryKernelRankTailResidual.Data.cold BinaryKernelRankTailResidual.Data.cold_le BinaryKernelRankTailResidual.Data.cold_nonneg BinaryKernelRankTailResidual.Data.factorialPower BinaryKernelRankTailResidual.Data.finalSource BinaryKernelRankTailResidual.Data.hot BinaryKernelRankTailResidual.Data.hot_nonneg BinaryKernelRankTailResidual.Data.numericalMargin BinaryKernelRankTailResidual.Data.residualChoice BinaryKernelRankTailResidual.Data.source BinaryKernelRankTailResidual.Data.summed BinaryKernelRankTailResidual.Data.tail_gap BinaryKernelRankTailResidual.Data.theta BinaryKernelRankTailResidual.Data.width CertifiedFourPairCharacterModel CertifiedFourPairCharacterModel.quotientSummedPackage CertifiedFourPairCharacterModel.source CertifiedFourPairEasyModel CertifiedFourPairEasyModel.quotientSummedEnvelope CertifiedFourPairEasyModel.quotientSummedPackage CertifiedFourPairEasyModel.source DegreeSixSelfComparatorSource.source DegreeTwoSixPairRepresentativeSource PreE7AbstractS4Source PreE7AbstractS4Source.toRankTailOwnerSource PreE7CentralProductRankTailData PreE7CentralProductRankTailData.quotientSummedEnvelope PreE7CompleteCharacterIntervalNumerics PreE7CompleteCharacterIntervalNumerics.toRankTailSourceOrYonedaTop PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7DegreeEightCentralProductSource.rankTailOwnerSource PreE7DegreeSixCentralProductSource PreE7DegreeSixCentralProductSource.rankTailOwnerSource PreE7DegreeSixS3C2Source PreE7DegreeSixS3C2Source.source PreE7DegreeSixS3Source PreE7DegreeSixS3Source.source PreE7DegreeTwoPairQuotientGrowthPackage PreE7DegreeTwoPairQuotientGrowthPackage.comapEquiv PreE7DegreeTwoPairQuotientGrowthPackage.exceptionalGrowth PreE7DegreeTwoPairQuotientGrowthPackage.ofZero PreE7DegreeTwoPairQuotientGrowthPackage.package PreE7DegreeTwoPairQuotientSummedEnvelope PreE7DegreeTwoPairQuotientSummedEnvelope.R PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.comapEquiv PreE7DegreeTwoPairQuotientSummedEnvelope.eta PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.finiteR PreE7DegreeTwoPairQuotientSummedEnvelope.groupR PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.summed PreE7DegreeTwoPairQuotientSummedEnvelope.theta PreE7DegreeTwoPairQuotientSummedPackage PreE7DegreeTwoPairQuotientSummedPackage.action PreE7DegreeTwoPairQuotientSummedPackage.action_injective PreE7DegreeTwoPairQuotientSummedPackage.comapEquiv PreE7DegreeTwoPairQuotientSummedPackage.envelope PreE7DegreeTwoPairQuotientSummedPackage.v PreE7DegreeTwoPairSummedSource PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_le_D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.delta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.eta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.parameters PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.summed PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.theta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.NumericalMargin PreE7DegreeTwoPairSummedSource.NumericalMargin.D PreE7DegreeTwoPairSummedSource.NumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.NumericalMargin.combinedEta PreE7DegreeTwoPairSummedSource.NumericalMargin.combined_summed PreE7DegreeTwoPairSummedSource.NumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.NumericalMargin.delta PreE7DegreeTwoPairSummedSource.NumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.NumericalMargin.parameters PreE7DegreeTwoPairSummedSource.NumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.NumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.R PreE7DegreeTwoPairSummedSource.action PreE7DegreeTwoPairSummedSource.action_injective PreE7DegreeTwoPairSummedSource.coldCoefficient PreE7DegreeTwoPairSummedSource.eta PreE7DegreeTwoPairSummedSource.exceptionalRaw PreE7DegreeTwoPairSummedSource.exceptionalScalar PreE7DegreeTwoPairSummedSource.finiteR PreE7DegreeTwoPairSummedSource.groupR PreE7DegreeTwoPairSummedSource.mainCoefficient PreE7DegreeTwoPairSummedSource.summed PreE7DegreeTwoPairSummedSource.theta PreE7DegreeTwoPairSummedSource.toResidualChoice PreE7DegreeTwoPairSummedSource.toResidualChoiceAdditive PreE7DegreeTwoPairSummedSource.v PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SelfComparatorSource PreE7SelfComparatorSource.toRankTailSourceOrYonedaTop PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleMarginData PreE7SemisimpleMarginData.toRankTailOwnerSource PreE7SmallAdditiveData PreE7SmallAdditiveData.quotientSummedEnvelope PreE7UniformQuotientTailSourceData PreE7UniformQuotientTailSourceData.toRankTailSourceOrYonedaTop PreE7Y1ActionCertificate.quotientSummedEnvelope PrimitiveAffineCyclicSource.toRankTailOwnerSource PrimitiveAffineDegreeNineCentralSource.toRankTailOwnerSource PrimitiveAffineDegreeSixOddIndexTailSource.source PrimitiveAffineDegreeTwentyFiveCentralSource.toRankTailOwnerSource PrimitiveAffineDimensionOrderTailSource.toRankTailOwnerSource PrimitiveAffineImprimitiveBlockTransfer.ComponentSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoEightPairRepresentativeSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoEightPairResidualSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoGeneralSourceResidualAssembly.sixPairSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoGeneralSourceResidualAssembly.source_of_endpoints PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoPairRepresentativeSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoSixteenPairRepresentativeSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoSixteenPairResidualSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoTwelvePairRepresentativeSource PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoTwelvePairResidualSource PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData.consume PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData.residualSource PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData.source PrimitiveAffineImprimitiveBlockTransfer.boundedCompleteCharacterSource PrimitiveAffineImprimitiveBlockTransfer.degreeFiveCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeFiveFourTranslationSource PrimitiveAffineImprimitiveBlockTransfer.degreeFiveResidualCharacterSource PrimitiveAffineImprimitiveBlockTransfer.degreeFourCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeNineResidualCharacterSource PrimitiveAffineImprimitiveBlockTransfer.degreeNineWholeCoreCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeThreeEightTranslationSource PrimitiveAffineImprimitiveBlockTransfer.degreeTwoEightPairResidualSource_of_representative PrimitiveAffineImprimitiveBlockTransfer.degreeTwoSixteenPairResidualSource_of_representative PrimitiveAffineImprimitiveBlockTransfer.degreeTwoSmallPairSource_of_representative PrimitiveAffineImprimitiveBlockTransfer.degreeTwoTwelvePairResidualSource_of_representative PrimitiveAffineImprimitiveBlockTransfer.topTranslationLayerSource PrimitiveAffineImprimitiveBlockTransfer.translationLayerSource PrimitiveAffineMediumOddSource.primitiveAffineMediumOdd_rankTailOwnerSourceData PrimitiveAffineMediumOddSource.source121 PrimitiveAffineMediumOddSource.source125 PrimitiveAffineMediumOddSource.source169 PrimitiveAffineMediumOddSource.source243 PrimitiveAffineMediumOddSource.source289 PrimitiveAffineNonsolubleSource.rankTailOwnerSourceDataOfMargin PrimitiveAffineOrderTailSource.toRankTailOwnerSource PrimitiveAffinePrimeDegreeSource.cyclicOwner PrimitiveAffineResidualDegreeSource PrimitiveAffineSolubleOddOrderSource.toRankTailOwnerSource PrimitiveAffineSolubleSource.toRankTailOwnerSource PublishedDegreeTwoFourPairRow PublishedDegreeTwoFourPairRow.quotientSummedPackage PublishedDegreeTwoFourPairRow.source PublishedDegreeTwoThreePairModel PublishedDegreeTwoThreePairModel.source PublishedFourPairCentralModel PublishedFourPairCentralModel.quotientSummedEnvelope PublishedFourPairCentralModel.quotientSummedPackage PublishedFourPairCentralModel.source PublishedThreePairCentralModel PublishedThreePairCentralModel.rankTailSource PublishedThreePairEasyModel PublishedThreePairEasyModel.source RelativeCompleteSourceEnvelope.toRankTailSourceOrYonedaTopOfMargin actualSixteenPairRepresentativeSource degreeTwoFourPairLiteralPackage degreeTwoFourPairRepresentativePackage degreeTwoFourPairSource degreeTwoThreePairRepresentativeSource degreeTwoThreePairSource_of_representative preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop primitiveAffineEvenSoluble_rankTailOwnerSourceData primitiveAffineLarge_rankTailOwnerSourceData primitiveAffinePrimeDegree_rankTailOwnerSourceData primitiveAffineSolubleSmallCentral_rankTailOwnerSourceData
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer hiding ComponentSource DegreeTwoEightPairRepresentativeSource DegreeTwoEightPairResidualSource DegreeTwoGeneralSourceResidualAssembly.sixPairSource DegreeTwoGeneralSourceResidualAssembly.source_of_endpoints DegreeTwoPairRepresentativeSource DegreeTwoSixteenPairRepresentativeSource DegreeTwoSixteenPairResidualSource DegreeTwoTwelvePairRepresentativeSource DegreeTwoTwelvePairResidualSource PreE7PrimitiveAffineExceptionalCellConsumerData PreE7PrimitiveAffineExceptionalCellConsumerData.consume PreE7PrimitiveAffineExceptionalCellConsumerData.residualSource PreE7PrimitiveAffineImprimitiveComponentSourceData PreE7PrimitiveAffineImprimitiveComponentSourceData.source boundedCompleteCharacterSource degreeFiveCharacterIntervalSource degreeFiveFourTranslationSource degreeFiveResidualCharacterSource degreeFourCharacterIntervalSource degreeNineResidualCharacterSource degreeNineWholeCoreCharacterIntervalSource degreeThreeEightTranslationSource degreeTwoEightPairResidualSource_of_representative degreeTwoSixteenPairResidualSource_of_representative degreeTwoSmallPairSource_of_representative degreeTwoTwelvePairResidualSource_of_representative topTranslationLayerSource translationLayerSource
open _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
/-- Universal actual16-pair representative source, without published16. -/
def actualSixteenPairRepresentativeSource
    (hMN : McIverNeumannPermutationGeneratorBound) : DegreeTwoSixteenPairRepresentativeSource :=
  fun p => SixteenPairActualComparatorSource.source p (preE7PairFrame 16 p) hMN

end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu
