
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoFourPairsGrowthPackage
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoCentralProductLiteralEnvelope
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoFourPairsCentralSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoFourPairsCharacterSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoFourPairsClassification
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoFourPairsEasySource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoFourPairsLiteralEnvelope
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairQuotientPackage
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairSummedSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoRawExceptionalGrowth
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoY1RawEnvelope

/-!
# Weighted sources: `PrimitiveAffineDegreeTwoFourPairsGrowthPackage`

The weighted large residual sector needs the classification sources of `PrimitiveAffineDegreeTwoFourPairsGrowthPackage`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineDegreeTwoFourPairsGrowthPackage`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineDegreeTwoFourPairsGrowthPackage`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding CertifiedFourPairCharacterModel CertifiedFourPairCharacterModel.quotientGrowthPackage CertifiedFourPairCharacterModel.quotientSummedPackage CertifiedFourPairCharacterModel.source CertifiedFourPairEasyModel CertifiedFourPairEasyModel.quotientGrowthPackage CertifiedFourPairEasyModel.quotientSummedEnvelope CertifiedFourPairEasyModel.quotientSummedPackage CertifiedFourPairEasyModel.source DegreeSixSelfComparatorSource.source PreE7AbstractS4Source PreE7AbstractS4Source.toRankTailOwnerSource PreE7CentralProductRankTailData PreE7CentralProductRankTailData.quotientSummedEnvelope PreE7CompleteCharacterIntervalNumerics PreE7CompleteCharacterIntervalNumerics.toRankTailSourceOrYonedaTop PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7DegreeEightCentralProductSource.rankTailOwnerSource PreE7DegreeSixCentralProductSource PreE7DegreeSixS3C2Source PreE7DegreeSixS3C2Source.source PreE7DegreeSixS3Source PreE7DegreeSixS3Source.source PreE7DegreeTwoPairQuotientGrowthPackage PreE7DegreeTwoPairQuotientGrowthPackage.comapEquiv PreE7DegreeTwoPairQuotientGrowthPackage.exceptionalGrowth PreE7DegreeTwoPairQuotientGrowthPackage.ofZero PreE7DegreeTwoPairQuotientGrowthPackage.package PreE7DegreeTwoPairQuotientSummedEnvelope PreE7DegreeTwoPairQuotientSummedEnvelope.R PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.comapEquiv PreE7DegreeTwoPairQuotientSummedEnvelope.eta PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.finiteR PreE7DegreeTwoPairQuotientSummedEnvelope.groupR PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.summed PreE7DegreeTwoPairQuotientSummedEnvelope.theta PreE7DegreeTwoPairQuotientSummedPackage PreE7DegreeTwoPairQuotientSummedPackage.action PreE7DegreeTwoPairQuotientSummedPackage.action_injective PreE7DegreeTwoPairQuotientSummedPackage.comapEquiv PreE7DegreeTwoPairQuotientSummedPackage.envelope PreE7DegreeTwoPairQuotientSummedPackage.v PreE7DegreeTwoPairSummedSource PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_le_D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.delta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.eta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.parameters PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.summed PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.theta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.NumericalMargin PreE7DegreeTwoPairSummedSource.NumericalMargin.D PreE7DegreeTwoPairSummedSource.NumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.NumericalMargin.combinedEta PreE7DegreeTwoPairSummedSource.NumericalMargin.combined_summed PreE7DegreeTwoPairSummedSource.NumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.NumericalMargin.delta PreE7DegreeTwoPairSummedSource.NumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.NumericalMargin.parameters PreE7DegreeTwoPairSummedSource.NumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.NumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.R PreE7DegreeTwoPairSummedSource.action PreE7DegreeTwoPairSummedSource.action_injective PreE7DegreeTwoPairSummedSource.coldCoefficient PreE7DegreeTwoPairSummedSource.eta PreE7DegreeTwoPairSummedSource.exceptionalRaw PreE7DegreeTwoPairSummedSource.exceptionalScalar PreE7DegreeTwoPairSummedSource.finiteR PreE7DegreeTwoPairSummedSource.groupR PreE7DegreeTwoPairSummedSource.mainCoefficient PreE7DegreeTwoPairSummedSource.summed PreE7DegreeTwoPairSummedSource.theta PreE7DegreeTwoPairSummedSource.toResidualChoice PreE7DegreeTwoPairSummedSource.toResidualChoiceAdditive PreE7DegreeTwoPairSummedSource.v PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SelfComparatorSource PreE7SelfComparatorSource.toRankTailSourceOrYonedaTop PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PreE7SmallAdditiveData.quotientSummedEnvelope PreE7UniformQuotientTailSourceData PreE7UniformQuotientTailSourceData.toRankTailSourceOrYonedaTop PreE7Y1ActionCertificate.quotientSummedEnvelope PrimitiveAffineCyclicSource.toRankTailOwnerSource PrimitiveAffineDegreeNineCentralSource.toRankTailOwnerSource PrimitiveAffineDegreeSixOddIndexTailSource.source PrimitiveAffineDegreeTwentyFiveCentralSource.toRankTailOwnerSource PrimitiveAffineDimensionOrderTailSource.toRankTailOwnerSource PrimitiveAffineImprimitiveBlockTransfer.ComponentSource PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData.consume PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData.residualSource PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData.source PrimitiveAffineImprimitiveBlockTransfer.boundedCompleteCharacterSource PrimitiveAffineImprimitiveBlockTransfer.degreeFiveCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeFiveFourTranslationSource PrimitiveAffineImprimitiveBlockTransfer.degreeFourCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeThreeEightTranslationSource PrimitiveAffineImprimitiveBlockTransfer.topTranslationLayerSource PrimitiveAffineImprimitiveBlockTransfer.translationLayerSource PrimitiveAffineMediumOddSource.primitiveAffineMediumOdd_rankTailOwnerSourceData PrimitiveAffineMediumOddSource.source121 PrimitiveAffineMediumOddSource.source125 PrimitiveAffineMediumOddSource.source169 PrimitiveAffineMediumOddSource.source243 PrimitiveAffineMediumOddSource.source289 PrimitiveAffineNonsolubleSource.rankTailOwnerSourceDataOfMargin PrimitiveAffineOrderTailSource.toRankTailOwnerSource PrimitiveAffinePrimeDegreeSource.cyclicOwner PrimitiveAffineSolubleOddOrderSource.toRankTailOwnerSource PrimitiveAffineSolubleSource.toRankTailOwnerSource PublishedDegreeTwoFourPairRow PublishedDegreeTwoFourPairRow.quotientGrowthPackage PublishedDegreeTwoFourPairRow.quotientGrowthPackage_package PublishedDegreeTwoFourPairRow.quotientSummedPackage PublishedDegreeTwoFourPairRow.source PublishedFourPairCentralModel PublishedFourPairCentralModel.quotientGrowthPackage PublishedFourPairCentralModel.quotientSummedEnvelope PublishedFourPairCentralModel.quotientSummedPackage PublishedFourPairCentralModel.source PublishedThreePairCentralModel PublishedThreePairEasyModel PublishedThreePairEasyModel.source RelativeCompleteSourceEnvelope.toRankTailSourceOrYonedaTopOfMargin degreeTwoFourPairLiteralGrowthPackage degreeTwoFourPairLiteralGrowthPackage_package degreeTwoFourPairLiteralPackage degreeTwoFourPairRepresentativeGrowthPackage degreeTwoFourPairRepresentativeGrowthPackage_package degreeTwoFourPairRepresentativePackage degreeTwoFourPairSource preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop primitiveAffineEvenSoluble_rankTailOwnerSourceData primitiveAffineLarge_rankTailOwnerSourceData primitiveAffinePrimeDegree_rankTailOwnerSourceData primitiveAffineSolubleSmallCentral_rankTailOwnerSourceData
private theorem y1_rawExceptional_eq_rankTail
    {w : ℕ} {U : PreE7NonPairActionClass w}
    (b : ℕ) :
    PreE7Y1ActionCertificate.rawExceptional
        (w := w) (U := U) b =
      rankTail51RawExceptional
        (PreE7B6ActionCertificate.normalCount
          (preE7NonPairAction w U)) b := by
  unfold PreE7Y1ActionCertificate.rawExceptional
    rankTail51RawExceptional
  ring

private theorem central_rawExceptional_eq_rankTail
    {Q : Type} [Group Q] [Finite Q]
    (D : PreE7CentralProductRankTailData Q) (b : ℕ) :
    D.literalExceptionalEnvelope b =
      rankTail51RawExceptional
        (2 * PreE7CentralProductRankTailData.normalCount D) b := by
  rfl

namespace CertifiedFourPairEasyModel
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.CertifiedFourPairEasyModel hiding quotientGrowthPackage quotientSummedEnvelope quotientSummedPackage source
/-- The easy four-pair rows retain the raw quadratic reserve.  The linear
and abstract-S4 rows have zero exceptional term; Y1 uses the common
`51/200` rank-tail square completion. -/
noncomputable def quotientGrowthPackage
    (lit : PreE7CharacterLiterature)
    {U : PreE7NonPairActionClass 8}
    (M : CertifiedFourPairEasyModel U) :
    PreE7DegreeTwoPairQuotientGrowthPackage
      (preE7NonPairAction 8 U) := by
  cases M with
  | linear S =>
      cases S with
      | gl e h =>
          let P := (_root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.CertifiedFourPairEasyModel.quotientSummedPackage (M := (CertifiedFourPairEasyModel.linear (.gl e h)))) lit
          apply PreE7DegreeTwoPairQuotientGrowthPackage.ofZero P
          rfl
      | sl e h =>
          let P := (_root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.CertifiedFourPairEasyModel.quotientSummedPackage (M := (CertifiedFourPairEasyModel.linear (.sl e h)))) lit
          apply PreE7DegreeTwoPairQuotientGrowthPackage.ofZero P
          rfl
  | abstractSymmetricFour e =>
      let P := (_root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.CertifiedFourPairEasyModel.quotientSummedPackage (M := (CertifiedFourPairEasyModel.abstractSymmetricFour e))) lit
      apply PreE7DegreeTwoPairQuotientGrowthPackage.ofZero P
      rfl
  | repeatedNaturalA4 S =>
      refine
        { package :=
            (_root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.CertifiedFourPairEasyModel.quotientSummedPackage (M := (CertifiedFourPairEasyModel.repeatedNaturalA4 S))) lit
          exceptionalGrowth := ?_ }
      intro hcoarse
      let K : ℝ := PreE7B6ActionCertificate.normalCount
        (preE7NonPairAction 8 U)
      have hK : 0 ≤ K := by
        dsimp [K]
        exact Nat.cast_nonneg _
      have H := rankTail51RawExceptional_bound hcoarse hK
      change RawQuadraticExceptionalBound
        (((_root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7Y1ActionCertificate.quotientSummedEnvelope (S := S)) lit).exceptionalRaw)
      have hfun :
          ((_root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7Y1ActionCertificate.quotientSummedEnvelope (S := S)) lit).exceptionalRaw =
            rankTail51RawExceptional K := by
        funext b
        exact y1_rawExceptional_eq_rankTail b
      rw [hfun]
      exact H

end CertifiedFourPairEasyModel
namespace CertifiedFourPairCharacterModel
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.CertifiedFourPairCharacterModel hiding quotientGrowthPackage quotientSummedPackage source
/-- Character-interval rows have no correlated exceptional term. -/
noncomputable def quotientGrowthPackage
    {U : PreE7NonPairActionClass 8}
    (M : CertifiedFourPairCharacterModel U)
    (hZmud : ZmudFaithfulCharacterTupleInput)
    (lit : PreE7CharacterLiterature) :
    PreE7DegreeTwoPairQuotientGrowthPackage
      (preE7NonPairAction 8 U) := by
  apply PreE7DegreeTwoPairQuotientGrowthPackage.ofZero
    ((_root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.CertifiedFourPairCharacterModel.quotientSummedPackage (M := M)) hZmud lit)
  rfl

end CertifiedFourPairCharacterModel
namespace PublishedFourPairCentralModel
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PublishedFourPairCentralModel hiding quotientGrowthPackage quotientSummedEnvelope quotientSummedPackage source
/-- The two central-product rows use the same raw rank-tail deficit as Y1,
with their exact literal normal-menu coefficient. -/
noncomputable def quotientGrowthPackage
    {U : PreE7NonPairActionClass 8}
    (M : PublishedFourPairCentralModel U) :
    PreE7DegreeTwoPairQuotientGrowthPackage
      (preE7NonPairAction 8 U) := by
  refine
    { package := (_root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PublishedFourPairCentralModel.quotientSummedPackage (M := M))
      exceptionalGrowth := ?_ }
  intro hcoarse
  let K : ℝ := 2 * PreE7CentralProductRankTailData.normalCount M.literalData
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (by norm_num)
      (PreE7CentralProductRankTailData.normalCount_nonneg M.literalData)
  have H := rankTail51RawExceptional_bound hcoarse hK
  change RawQuadraticExceptionalBound
    (((_root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7CentralProductRankTailData.quotientSummedEnvelope (D := M.literalData))).exceptionalRaw)
  have hfun :
      ((_root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7CentralProductRankTailData.quotientSummedEnvelope (D := M.literalData))).exceptionalRaw =
        rankTail51RawExceptional K := by
    funext b
    exact central_rawExceptional_eq_rankTail M.literalData b
  rw [hfun]
  exact H

end PublishedFourPairCentralModel
namespace PublishedDegreeTwoFourPairRow
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PublishedDegreeTwoFourPairRow hiding quotientGrowthPackage quotientGrowthPackage_package quotientSummedPackage source
/-- Every published nonbinary four-pair row now carries both its compressed
raw envelope and the quadratic reserve needed after affine prepending. -/
noncomputable def quotientGrowthPackage
    (hZmud : ZmudFaithfulCharacterTupleInput)
    (lit : PreE7CharacterLiterature)
    {U : PreE7NonPairActionClass 8}
    (M : PublishedDegreeTwoFourPairRow U) :
    PreE7DegreeTwoPairQuotientGrowthPackage
      (preE7NonPairAction 8 U) :=
  match M with
  | .easy M => _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.CertifiedFourPairEasyModel.quotientGrowthPackage lit M
  | .central M => _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PublishedFourPairCentralModel.quotientGrowthPackage M
  | .character M => _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.CertifiedFourPairCharacterModel.quotientGrowthPackage M hZmud lit

/-- Forgetting the exceptional-growth proof recovers the original summed
package row exactly.  This projection lemma keeps later affine transports
from having to unfold the row-specific reserve proof. -/
@[simp] theorem quotientGrowthPackage_package
    (hZmud : ZmudFaithfulCharacterTupleInput)
    (lit : PreE7CharacterLiterature)
    {U : PreE7NonPairActionClass 8}
    (M : PublishedDegreeTwoFourPairRow U) :
    ((_root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PublishedDegreeTwoFourPairRow.quotientGrowthPackage (M := M)) hZmud lit).package =
      (_root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PublishedDegreeTwoFourPairRow.quotientSummedPackage (M := M)) hZmud lit := by
  cases M with
  | easy M =>
      cases M with
      | linear S => cases S <;> rfl
      | abstractSymmetricFour e => rfl
      | repeatedNaturalA4 S => rfl
  | central M => rfl
  | character M => rfl

end PublishedDegreeTwoFourPairRow
/-- Growth package on the selected four-pair catalogue representative. -/
noncomputable def degreeTwoFourPairRepresentativeGrowthPackage
    (hZmud : ZmudFaithfulCharacterTupleInput)
    (lit : PreE7CharacterLiterature)
    (published : PublishedDegreeTwoFourPairClassification)
    (p : PreE7PairActionClass 4) :
    PreE7DegreeTwoPairQuotientGrowthPackage (preE7PairAction 4 p) := by
  simpa only [preE7FourPairNonPairAction_literal] using!
    (_root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PublishedDegreeTwoFourPairRow.quotientGrowthPackage (M := (Classical.choice (published p)))) hZmud lit

/-- The representative growth wrapper projects to the representative
summed package used by the independent numerical theorem. -/
@[simp] theorem degreeTwoFourPairRepresentativeGrowthPackage_package
    (hZmud : ZmudFaithfulCharacterTupleInput)
    (lit : PreE7CharacterLiterature)
    (published : PublishedDegreeTwoFourPairClassification)
    (p : PreE7PairActionClass 4) :
    (degreeTwoFourPairRepresentativeGrowthPackage hZmud lit published p).package =
      degreeTwoFourPairRepresentativePackage hZmud lit published p := by
  simp only [degreeTwoFourPairRepresentativeGrowthPackage,
    degreeTwoFourPairRepresentativePackage,
    PublishedDegreeTwoFourPairRow.quotientGrowthPackage_package]

/-- Literal block-native four-pair package, including its pre-pointing
quadratic exceptional reserve. -/
noncomputable def degreeTwoFourPairLiteralGrowthPackage
    (hZmud : ZmudFaithfulCharacterTupleInput)
    (lit : PreE7CharacterLiterature)
    (published : PublishedDegreeTwoFourPairClassification)
    (A : Subgroup (Equiv.Perm (Fin 8)))
    (hA : ¬ IsPGroup 2 A)
    (htrans : MulAction.IsPretransitive A (Fin 8))
    (F : BinaryPairFrame A (Fin 4)) :
    PreE7DegreeTwoPairQuotientGrowthPackage A := by
  let C := fourPairRepresentativeChart A hA htrans F
  exact (degreeTwoFourPairRepresentativeGrowthPackage hZmud lit published
    C.representative).comapEquiv C.sourceEquiv

/-- Pullback to the literal action preserves the same underlying summed
package. -/
@[simp] theorem degreeTwoFourPairLiteralGrowthPackage_package
    (hZmud : ZmudFaithfulCharacterTupleInput)
    (lit : PreE7CharacterLiterature)
    (published : PublishedDegreeTwoFourPairClassification)
    (A : Subgroup (Equiv.Perm (Fin 8)))
    (hA : ¬ IsPGroup 2 A)
    (htrans : MulAction.IsPretransitive A (Fin 8))
    (F : BinaryPairFrame A (Fin 4)) :
    (degreeTwoFourPairLiteralGrowthPackage hZmud lit published
      A hA htrans F).package =
      degreeTwoFourPairLiteralPackage hZmud lit published
        A hA htrans F := by
  simp only [degreeTwoFourPairLiteralGrowthPackage,
    degreeTwoFourPairLiteralPackage,
    PreE7DegreeTwoPairQuotientGrowthPackage.comapEquiv,
    degreeTwoFourPairRepresentativeGrowthPackage_package]

end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
