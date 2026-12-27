
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeThree.PrimitiveAffineDegreeThreePairNumericalLift
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeThree.PrimitiveAffineDegreeThreeRawExceptionalDecay
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeThree.PrimitiveAffineDegreeThreeSignedQuotientSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairQuotientPackage
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairSummedSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoRawExceptionalGrowth

/-!
# Weighted sources: `PrimitiveAffineDegreeThreePairNumericalLift`

The weighted large residual sector needs the classification sources of `PrimitiveAffineDegreeThreePairNumericalLift`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineDegreeThreePairNumericalLift`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineDegreeThreePairNumericalLift`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7DegreeTwoPairQuotientGrowthPackage PreE7DegreeTwoPairQuotientGrowthPackage.comapEquiv PreE7DegreeTwoPairQuotientGrowthPackage.exceptionalGrowth PreE7DegreeTwoPairQuotientGrowthPackage.ofZero PreE7DegreeTwoPairQuotientGrowthPackage.package PreE7DegreeTwoPairQuotientSummedEnvelope PreE7DegreeTwoPairQuotientSummedEnvelope.R PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.comapEquiv PreE7DegreeTwoPairQuotientSummedEnvelope.eta PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.finiteR PreE7DegreeTwoPairQuotientSummedEnvelope.groupR PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.summed PreE7DegreeTwoPairQuotientSummedEnvelope.theta PreE7DegreeTwoPairQuotientSummedPackage PreE7DegreeTwoPairQuotientSummedPackage.action PreE7DegreeTwoPairQuotientSummedPackage.action_injective PreE7DegreeTwoPairQuotientSummedPackage.comapEquiv PreE7DegreeTwoPairQuotientSummedPackage.envelope PreE7DegreeTwoPairQuotientSummedPackage.v PreE7DegreeTwoPairSummedSource PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_le_D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.delta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.eta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.parameters PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.summed PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.theta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.NumericalMargin PreE7DegreeTwoPairSummedSource.NumericalMargin.D PreE7DegreeTwoPairSummedSource.NumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.NumericalMargin.combinedEta PreE7DegreeTwoPairSummedSource.NumericalMargin.combined_summed PreE7DegreeTwoPairSummedSource.NumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.NumericalMargin.delta PreE7DegreeTwoPairSummedSource.NumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.NumericalMargin.parameters PreE7DegreeTwoPairSummedSource.NumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.NumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.R PreE7DegreeTwoPairSummedSource.action PreE7DegreeTwoPairSummedSource.action_injective PreE7DegreeTwoPairSummedSource.coldCoefficient PreE7DegreeTwoPairSummedSource.eta PreE7DegreeTwoPairSummedSource.exceptionalRaw PreE7DegreeTwoPairSummedSource.exceptionalScalar PreE7DegreeTwoPairSummedSource.finiteR PreE7DegreeTwoPairSummedSource.groupR PreE7DegreeTwoPairSummedSource.mainCoefficient PreE7DegreeTwoPairSummedSource.summed PreE7DegreeTwoPairSummedSource.theta PreE7DegreeTwoPairSummedSource.toResidualChoice PreE7DegreeTwoPairSummedSource.toResidualChoiceAdditive PreE7DegreeTwoPairSummedSource.v PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PrimitiveAffineCyclicSource.toRankTailOwnerSource PrimitiveAffineDegreeNineCentralSource.toRankTailOwnerSource PrimitiveAffineDegreeTwentyFiveCentralSource.toRankTailOwnerSource PrimitiveAffineDimensionOrderTailSource.toRankTailOwnerSource PrimitiveAffineImprimitiveBlockTransfer.ComponentSource PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.D PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.D_nonneg PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.T PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.T_le_D PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.T_nonneg PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.alpha PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.alpha_eq PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.coldCoefficient_le PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.cutoff PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.delta PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.eta PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.eta_le PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.mainCoefficient_le PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.margin PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.parameters PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.source PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.theta PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.theta_le PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.total_growth PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics.width_upper PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientSourceData PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientSourceData.source PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData.source PrimitiveAffineImprimitiveBlockTransfer.degreeFiveFourTranslationSource PrimitiveAffineImprimitiveBlockTransfer.degreeThreeEightTranslationSource PrimitiveAffineImprimitiveBlockTransfer.degreeThreeIdentitySignedQuotientSource PrimitiveAffineImprimitiveBlockTransfer.prependSignedQuotientGrowth_exceptional PrimitiveAffineImprimitiveBlockTransfer.prependSignedQuotientSummedSource PrimitiveAffineImprimitiveBlockTransfer.translationLayerSource PrimitiveAffineImprimitiveBlockTransfer.translationLayerSourceOver PrimitiveAffineMediumOddSource.primitiveAffineMediumOdd_rankTailOwnerSourceData PrimitiveAffineMediumOddSource.source121 PrimitiveAffineMediumOddSource.source125 PrimitiveAffineMediumOddSource.source169 PrimitiveAffineMediumOddSource.source243 PrimitiveAffineMediumOddSource.source289 PrimitiveAffineNonsolubleSource.rankTailOwnerSourceDataOfMargin PrimitiveAffineOrderTailSource.toRankTailOwnerSource PrimitiveAffinePrimeDegreeSource.cyclicOwner PrimitiveAffineSolubleOddOrderSource.toRankTailOwnerSource PrimitiveAffineSolubleSource.toRankTailOwnerSource RelativeCompleteSourceEnvelope.toRankTailSourceOrYonedaTopOfMargin preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop primitiveAffineEvenSoluble_rankTailOwnerSourceData primitiveAffineLarge_rankTailOwnerSourceData primitiveAffinePrimeDegree_rankTailOwnerSourceData primitiveAffineSolubleSmallCentral_rankTailOwnerSourceData
namespace PrimitiveAffineImprimitiveBlockTransfer
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer hiding ComponentSource DegreeThreeSignedQuotientAdditiveNumerics DegreeThreeSignedQuotientAdditiveNumerics.D DegreeThreeSignedQuotientAdditiveNumerics.D_nonneg DegreeThreeSignedQuotientAdditiveNumerics.T DegreeThreeSignedQuotientAdditiveNumerics.T_le_D DegreeThreeSignedQuotientAdditiveNumerics.T_nonneg DegreeThreeSignedQuotientAdditiveNumerics.alpha DegreeThreeSignedQuotientAdditiveNumerics.alpha_eq DegreeThreeSignedQuotientAdditiveNumerics.coldCoefficient_le DegreeThreeSignedQuotientAdditiveNumerics.cutoff DegreeThreeSignedQuotientAdditiveNumerics.delta DegreeThreeSignedQuotientAdditiveNumerics.eta DegreeThreeSignedQuotientAdditiveNumerics.eta_le DegreeThreeSignedQuotientAdditiveNumerics.mainCoefficient_le DegreeThreeSignedQuotientAdditiveNumerics.margin DegreeThreeSignedQuotientAdditiveNumerics.parameters DegreeThreeSignedQuotientAdditiveNumerics.source DegreeThreeSignedQuotientAdditiveNumerics.theta DegreeThreeSignedQuotientAdditiveNumerics.theta_le DegreeThreeSignedQuotientAdditiveNumerics.total_growth DegreeThreeSignedQuotientAdditiveNumerics.width_upper DegreeThreeSignedQuotientSourceData DegreeThreeSignedQuotientSourceData.source PreE7PrimitiveAffineImprimitiveComponentSourceData PreE7PrimitiveAffineImprimitiveComponentSourceData.source degreeFiveFourTranslationSource degreeThreeEightTranslationSource degreeThreeIdentitySignedQuotientSource prependSignedQuotientGrowth_exceptional prependSignedQuotientSummedSource translationLayerSource translationLayerSourceOver
variable {w : ℕ} {U : PreE7NonPairActionClass w}
  {basePoint : Fin w}
  (block : OriginalMinimalBlock
    (A := preE7NonPairAction w U) basePoint)
  (P : PrimitiveAffineProfile block.Component block.Fibre)
  [Nontrivial block.Fibre]
/-- Numerical obligations for the two rows after the literal ternary cost is
added.  `D` is allowed to dominate `T`; this does not merge their exponents,
and lets the global terminal menu charge both coefficient families through
one already controlled menu mass. -/
structure DegreeThreeSignedQuotientAdditiveNumerics
    (H : ElementaryLayerJointCapacityBound
      (elementaryChart block P).p
      (QuotientGroup.mk' (E block P))
      (QuotientGroup.mk'_surjective (E block P))
      (elementaryChart block P).quotientRepresentation
      (elementaryChart block P).originalKernelChart)
    (G : PreE7DegreeTwoPairQuotientGrowthPackage
      (preE7NonPairAction w U ⧸ E block P)) : Type where
  D : ℕ → ℝ
  T : ℕ → ℝ
  eta : ℝ
  theta : ℝ
  delta : ℝ
  cutoff : ℝ
  alpha : ℝ
  alpha_eq : alpha =
    (Real.logb 2 (elementaryChart block P).p /
        (elementaryChart block P).p * H.capacity + eta) + cutoff
  D_nonneg : ∀ b, 0 ≤ D b
  T_nonneg : ∀ b, 0 ≤ T b
  T_le_D : ∀ b, T b ≤ D b
  eta_le : G.package.envelope.eta ≤ eta
  theta_le : G.package.envelope.theta ≤ theta
  mainCoefficient_le : ∀ b,
    H.coefficient * G.package.envelope.mainCoefficient ≤ D b
  coldCoefficient_le : ∀ b,
    H.coefficient * G.package.envelope.coldCoefficient b ≤ T b
  width_upper : w ≤ 12288
  parameters : PreE7CharacterEntryParameters preE7CharacterRho w
    G.package.v
    (Real.logb 2 (elementaryChart block P).p /
        (elementaryChart block P).p * H.capacity + eta)
    delta cutoff alpha
    (Real.logb 2 (elementaryChart block P).p /
        (elementaryChart block P).p * H.capacity + theta)
  total_growth : ∀ b,
    D b ≤ (2 : ℝ) ^
      (16 * (w : ℝ) * Real.log ((w + b + 2 : ℕ) : ℝ) ^ 2)

namespace DegreeThreeSignedQuotientAdditiveNumerics
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientAdditiveNumerics hiding D D_nonneg T T_le_D T_nonneg alpha alpha_eq coldCoefficient_le cutoff delta eta eta_le mainCoefficient_le margin parameters source theta theta_le total_growth width_upper
variable
  {H : ElementaryLayerJointCapacityBound
    (elementaryChart block P).p
    (QuotientGroup.mk' (E block P))
    (QuotientGroup.mk'_surjective (E block P))
    (elementaryChart block P).quotientRepresentation
    (elementaryChart block P).originalKernelChart}
  {G : PreE7DegreeTwoPairQuotientGrowthPackage
    (preE7NonPairAction w U ⧸ E block P)}
private theorem additive_cell_le
    (N : DegreeThreeSignedQuotientAdditiveNumerics block P H G)
    (b : ℕ) (J : Subgroup (Equiv.Perm (Fin b))) :
    (((H.coefficient * G.package.envelope.mainCoefficient) *
          (2 : ℝ) ^
            (((Real.logb 2 (elementaryChart block P).p /
                (elementaryChart block P).p * H.capacity) +
                G.package.envelope.eta) * b)) *
          completeQuotientWeight (R := G.package.envelope.R) J +
      (H.coefficient * G.package.envelope.coldCoefficient b) *
          (2 : ℝ) ^
            (((Real.logb 2 (elementaryChart block P).p /
                (elementaryChart block P).p * H.capacity) +
                G.package.envelope.theta) * b)) ≤
      (N.D b * (2 : ℝ) ^
          (((Real.logb 2 (elementaryChart block P).p /
              (elementaryChart block P).p * H.capacity) + N.eta) * b)) *
        completeQuotientWeight (R := G.package.envelope.R) J +
      N.T b * (2 : ℝ) ^
          (((Real.logb 2 (elementaryChart block P).p /
              (elementaryChart block P).p * H.capacity) + N.theta) * b) := by
  let tau : ℝ := Real.logb 2 (elementaryChart block P).p /
    (elementaryChart block P).p * H.capacity
  have hb : (0 : ℝ) ≤ b := by positivity
  have hetaExp :
      (2 : ℝ) ^ ((tau + G.package.envelope.eta) * b) ≤
        (2 : ℝ) ^ ((tau + N.eta) * b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonneg_right _ hb
    linarith [N.eta_le]
  have hthetaExp :
      (2 : ℝ) ^ ((tau + G.package.envelope.theta) * b) ≤
        (2 : ℝ) ^ ((tau + N.theta) * b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonneg_right _ hb
    linarith [N.theta_le]
  have hmain0 : 0 ≤ H.coefficient *
      G.package.envelope.mainCoefficient :=
    mul_nonneg H.coefficient_nonneg
      G.package.envelope.mainCoefficient_nonneg
  have hcold0 : 0 ≤ H.coefficient *
      G.package.envelope.coldCoefficient b :=
    mul_nonneg H.coefficient_nonneg
      (G.package.envelope.coldCoefficient_nonneg b)
  have hZ0 : 0 ≤ completeQuotientWeight
      (R := G.package.envelope.R) J := completeQuotientWeight_nonneg J
  change
    ((H.coefficient * G.package.envelope.mainCoefficient) *
        (2 : ℝ) ^ ((tau + G.package.envelope.eta) * b)) *
          completeQuotientWeight (R := G.package.envelope.R) J +
      (H.coefficient * G.package.envelope.coldCoefficient b) *
        (2 : ℝ) ^ ((tau + G.package.envelope.theta) * b) ≤
      (N.D b * (2 : ℝ) ^ ((tau + N.eta) * b)) *
          completeQuotientWeight (R := G.package.envelope.R) J +
      N.T b * (2 : ℝ) ^ ((tau + N.theta) * b)
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ hZ0
    calc
      (H.coefficient * G.package.envelope.mainCoefficient) *
          (2 : ℝ) ^ ((tau + G.package.envelope.eta) * b) ≤
          (H.coefficient * G.package.envelope.mainCoefficient) *
            (2 : ℝ) ^ ((tau + N.eta) * b) :=
        mul_le_mul_of_nonneg_left hetaExp hmain0
      _ ≤ N.D b * (2 : ℝ) ^ ((tau + N.eta) * b) :=
        mul_le_mul_of_nonneg_right (N.mainCoefficient_le b) (by positivity)
  · calc
      (H.coefficient * G.package.envelope.coldCoefficient b) *
          (2 : ℝ) ^ ((tau + G.package.envelope.theta) * b) ≤
          (H.coefficient * G.package.envelope.coldCoefficient b) *
            (2 : ℝ) ^ ((tau + N.theta) * b) :=
        mul_le_mul_of_nonneg_left hthetaExp hcold0
      _ ≤ N.T b * (2 : ℝ) ^ ((tau + N.theta) * b) :=
        mul_le_mul_of_nonneg_right (N.coldCoefficient_le b) (by positivity)

/-- The generic additive certificate on the prepended complete source. -/
noncomputable def margin
    (N : DegreeThreeSignedQuotientAdditiveNumerics block P H G) :
    let S := prependSignedQuotientSummedSource block P H
      G.package.envelope G.package.v G.package.action
        G.package.action_injective
    S.AdditiveNumericalMargin := by
  let tau : ℝ := Real.logb 2 (elementaryChart block P).p /
    (elementaryChart block P).p * H.capacity
  let S := prependSignedQuotientSummedSource block P H
    G.package.envelope G.package.v G.package.action
      G.package.action_injective
  refine
    { D := N.D
      T := N.T
      eta := tau + N.eta
      theta := tau + N.theta
      delta := N.delta
      cutoff := N.cutoff
      alpha := N.alpha
      alpha_eq := ?_
      D_nonneg := N.D_nonneg
      T_nonneg := N.T_nonneg
      T_le_D := N.T_le_D
      width_upper := N.width_upper
      parameters := ?_
      total_growth := N.total_growth
      summed := ?_
      exceptional := prependSignedQuotientGrowth_exceptional block P H G
      weightedSummed := by
        intro b source W
        have hraw := S.weightedSummed b source W
        calc
          (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
              fusionCompleteSourceSum (preE7NonPairAction w U) source J) ≤
              ((∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
                (((H.coefficient * G.package.envelope.mainCoefficient) *
                  (2 : ℝ) ^ ((tau + G.package.envelope.eta) * b)) *
                    completeQuotientWeight (R := G.package.envelope.R) J +
                  (H.coefficient * G.package.envelope.coldCoefficient b) *
                    (2 : ℝ) ^ ((tau + G.package.envelope.theta) * b))) +
                W.bound * S.exceptionalRaw b) := by
            simpa only [S, prependSignedQuotientSummedSource, tau] using! hraw
          _ ≤ ((∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
                ((N.D b * (2 : ℝ) ^ ((tau + N.eta) * b)) *
                    completeQuotientWeight (R := G.package.envelope.R) J +
                  N.T b * (2 : ℝ) ^ ((tau + N.theta) * b))) +
                W.bound * S.exceptionalRaw b) := by
            exact add_le_add
              (Finset.sum_le_sum (fun J _ => mul_le_mul_of_nonneg_left
                (additive_cell_le block P N b J) (W.weight_nonneg J)))
              le_rfl
      rawExceptional := fun hc t =>
        prependSignedQuotientGrowth_rawExceptional block P H G hc t }
  · simpa only [tau] using! N.alpha_eq
  · simpa only [tau] using! N.parameters
  · intro b source
    have hraw := S.summed b source
    calc
      (∑ J : Subgroup (Equiv.Perm (Fin b)),
          fusionCompleteSourceSum (preE7NonPairAction w U) source J) ≤
          ((∑ J : Subgroup (Equiv.Perm (Fin b)),
            (((H.coefficient * G.package.envelope.mainCoefficient) *
              (2 : ℝ) ^ ((tau + G.package.envelope.eta) * b)) *
                completeQuotientWeight (R := G.package.envelope.R) J +
              (H.coefficient * G.package.envelope.coldCoefficient b) *
                (2 : ℝ) ^ ((tau + G.package.envelope.theta) * b))) +
            S.exceptionalRaw b) := by
        simpa only [S, prependSignedQuotientSummedSource, tau] using! hraw
      _ ≤ ((∑ J : Subgroup (Equiv.Perm (Fin b)),
            ((N.D b * (2 : ℝ) ^ ((tau + N.eta) * b)) *
                completeQuotientWeight (R := G.package.envelope.R) J +
              N.T b * (2 : ℝ) ^ ((tau + N.theta) * b))) +
            S.exceptionalRaw b) := by
        exact add_le_add
          (Finset.sum_le_sum (fun J _ => additive_cell_le block P N b J))
          le_rfl

/-- Final source object obtained from a literal pair package without erasing
its additive continuation row. -/
noncomputable def source
    (N : DegreeThreeSignedQuotientAdditiveNumerics block P H G) :
    PreE7RankTailSourceOrYonedaTopData w U := by
  let S := prependSignedQuotientSummedSource block P H
    G.package.envelope G.package.v G.package.action
      G.package.action_injective
  exact .inr (.inr (S.toResidualChoiceAdditive (N.margin block P)))

end DegreeThreeSignedQuotientAdditiveNumerics
end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
