
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeThree.PrimitiveAffineDegreeThreeRawExceptionalDecay
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeThree.PrimitiveAffineDegreeThreeSignedQuotientSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairQuotientPackage
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairSummedSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoRawExceptionalGrowth
import SymmetricSubgroupAsymptotics.OrderMoments.EarlierOrderPackage

/-!
# Weighted sources: `PrimitiveAffineDegreeThreeRawExceptionalDecay`

The weighted large residual sector needs the classification sources of `PrimitiveAffineDegreeThreeRawExceptionalDecay`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineDegreeThreeRawExceptionalDecay`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineDegreeThreeRawExceptionalDecay`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7DegreeTwoPairQuotientGrowthPackage PreE7DegreeTwoPairQuotientGrowthPackage.comapEquiv PreE7DegreeTwoPairQuotientGrowthPackage.exceptionalGrowth PreE7DegreeTwoPairQuotientGrowthPackage.ofZero PreE7DegreeTwoPairQuotientGrowthPackage.package PreE7DegreeTwoPairQuotientSummedEnvelope PreE7DegreeTwoPairQuotientSummedEnvelope.R PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.comapEquiv PreE7DegreeTwoPairQuotientSummedEnvelope.eta PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.finiteR PreE7DegreeTwoPairQuotientSummedEnvelope.groupR PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.summed PreE7DegreeTwoPairQuotientSummedEnvelope.theta PreE7DegreeTwoPairQuotientSummedPackage PreE7DegreeTwoPairQuotientSummedPackage.action PreE7DegreeTwoPairQuotientSummedPackage.action_injective PreE7DegreeTwoPairQuotientSummedPackage.comapEquiv PreE7DegreeTwoPairQuotientSummedPackage.envelope PreE7DegreeTwoPairQuotientSummedPackage.v PreE7DegreeTwoPairSummedSource PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_le_D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.delta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.eta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.parameters PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.summed PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.theta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.NumericalMargin PreE7DegreeTwoPairSummedSource.NumericalMargin.D PreE7DegreeTwoPairSummedSource.NumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.NumericalMargin.combinedEta PreE7DegreeTwoPairSummedSource.NumericalMargin.combined_summed PreE7DegreeTwoPairSummedSource.NumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.NumericalMargin.delta PreE7DegreeTwoPairSummedSource.NumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.NumericalMargin.parameters PreE7DegreeTwoPairSummedSource.NumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.NumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.R PreE7DegreeTwoPairSummedSource.action PreE7DegreeTwoPairSummedSource.action_injective PreE7DegreeTwoPairSummedSource.coldCoefficient PreE7DegreeTwoPairSummedSource.eta PreE7DegreeTwoPairSummedSource.exceptionalRaw PreE7DegreeTwoPairSummedSource.exceptionalScalar PreE7DegreeTwoPairSummedSource.finiteR PreE7DegreeTwoPairSummedSource.groupR PreE7DegreeTwoPairSummedSource.mainCoefficient PreE7DegreeTwoPairSummedSource.summed PreE7DegreeTwoPairSummedSource.theta PreE7DegreeTwoPairSummedSource.toResidualChoice PreE7DegreeTwoPairSummedSource.toResidualChoiceAdditive PreE7DegreeTwoPairSummedSource.v PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PrimitiveAffineCyclicSource.toRankTailOwnerSource PrimitiveAffineDegreeNineCentralSource.toRankTailOwnerSource PrimitiveAffineDegreeTwentyFiveCentralSource.toRankTailOwnerSource PrimitiveAffineDimensionOrderTailSource.toRankTailOwnerSource PrimitiveAffineImprimitiveBlockTransfer.ComponentSource PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientSourceData PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientSourceData.source PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData.source PrimitiveAffineImprimitiveBlockTransfer.degreeFiveFourTranslationSource PrimitiveAffineImprimitiveBlockTransfer.degreeThreeEightTranslationSource PrimitiveAffineImprimitiveBlockTransfer.prependSignedQuotientGrowth_exceptional PrimitiveAffineImprimitiveBlockTransfer.prependSignedQuotientSummedSource PrimitiveAffineImprimitiveBlockTransfer.translationLayerSource PrimitiveAffineImprimitiveBlockTransfer.translationLayerSourceOver PrimitiveAffineMediumOddSource.primitiveAffineMediumOdd_rankTailOwnerSourceData PrimitiveAffineMediumOddSource.source121 PrimitiveAffineMediumOddSource.source125 PrimitiveAffineMediumOddSource.source169 PrimitiveAffineMediumOddSource.source243 PrimitiveAffineMediumOddSource.source289 PrimitiveAffineNonsolubleSource.rankTailOwnerSourceDataOfMargin PrimitiveAffineOrderTailSource.toRankTailOwnerSource PrimitiveAffinePrimeDegreeSource.cyclicOwner PrimitiveAffineSolubleOddOrderSource.toRankTailOwnerSource PrimitiveAffineSolubleSource.toRankTailOwnerSource RelativeCompleteSourceEnvelope.toRankTailSourceOrYonedaTopOfMargin preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop primitiveAffineEvenSoluble_rankTailOwnerSourceData primitiveAffineLarge_rankTailOwnerSourceData primitiveAffinePrimeDegree_rankTailOwnerSourceData primitiveAffineSolubleSmallCentral_rankTailOwnerSourceData
/-- A raw exceptional term with a quadratic reserve keeps a reserve after it is charged with a
fixed factorial power. -/
def rawQuadraticExceptional_factorialPow {X : ℕ → ℝ} (R : RawQuadraticExceptionalBound X)
    (hX : ∀ b, 0 ≤ X b) (s : ℕ) :
    RawQuadraticExceptionalBound (fun b => (b.factorial : ℝ) ^ s * X b) := by
  let gamma : ℝ := R.rate / (2 * ((s : ℝ) + 1))
  have hgamma : 0 < gamma := div_pos R.rate_pos (by positivity)
  have hg2 : gamma * (2 * ((s : ℝ) + 1)) = R.rate := div_mul_cancel₀ _ (by positivity)
  have hsg : (s : ℝ) * gamma ≤ R.rate / 2 := by nlinarith
  let hs := Filter.eventually_atTop.mp (eventually_succ_le_two_rpow hgamma)
  let Ns : ℕ := Classical.choose hs
  have hNs : ∀ b ≥ Ns, ((b + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (gamma * (b : ℝ)) :=
    Classical.choose_spec hs
  refine
    { threshold := max R.threshold Ns
      rate := R.rate / 2
      constant := R.constant
      rate_pos := div_pos R.rate_pos (by norm_num)
      constant_pos := R.constant_pos
      bound := ?_ }
  intro b hb
  have h1 := R.bound b ((le_max_left _ _).trans hb)
  have hsucc := hNs b ((le_max_right _ _).trans hb)
  have hfac : (b.factorial : ℝ) ^ s ≤ (2 : ℝ) ^ ((s : ℝ) * gamma * (b : ℝ) ^ 2) := by
    have hfacR : (b.factorial : ℝ) ≤ ((b + 1 : ℕ) : ℝ) ^ b := by
      exact_mod_cast factorial_le_succ_pow b
    calc
      (b.factorial : ℝ) ^ s ≤ (((b + 1 : ℕ) : ℝ) ^ b) ^ s := pow_le_pow_left₀ (by positivity) hfacR s
      _ = ((b + 1 : ℕ) : ℝ) ^ (s * b) := by ring
      _ ≤ ((2 : ℝ) ^ (gamma * (b : ℝ))) ^ (s * b) := pow_le_pow_left₀ (by positivity) hsucc _
      _ = (2 : ℝ) ^ ((s : ℝ) * gamma * (b : ℝ) ^ 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        push_cast
        ring
  have hexp : (s : ℝ) * gamma * (b : ℝ) ^ 2 + ((1 / 16 : ℝ) - R.rate) * (b : ℝ) ^ 2 ≤
      ((1 / 16 : ℝ) - R.rate / 2) * (b : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hsg (sq_nonneg (b : ℝ))]
  calc
    (b.factorial : ℝ) ^ s * X b ≤
        (2 : ℝ) ^ ((s : ℝ) * gamma * (b : ℝ) ^ 2) *
          (R.constant * (2 : ℝ) ^ (((1 / 16 : ℝ) - R.rate) * (b : ℝ) ^ 2)) :=
      mul_le_mul hfac h1 (hX b) (by positivity)
    _ = R.constant * (2 : ℝ) ^ ((s : ℝ) * gamma * (b : ℝ) ^ 2 +
          ((1 / 16 : ℝ) - R.rate) * (b : ℝ) ^ 2) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring
    _ ≤ R.constant * (2 : ℝ) ^ (((1 / 16 : ℝ) - R.rate / 2) * (b : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
        R.constant_pos.le

namespace PrimitiveAffineImprimitiveBlockTransfer
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer hiding ComponentSource DegreeThreeSignedQuotientSourceData DegreeThreeSignedQuotientSourceData.source PreE7PrimitiveAffineImprimitiveComponentSourceData PreE7PrimitiveAffineImprimitiveComponentSourceData.source degreeFiveFourTranslationSource degreeThreeEightTranslationSource prependSignedQuotientGrowth_exceptional prependSignedQuotientSummedSource translationLayerSource translationLayerSourceOver
variable {w : ℕ} {U : PreE7NonPairActionClass w}
  {basePoint : Fin w}
  (block : OriginalMinimalBlock
    (A := preE7NonPairAction w U) basePoint)
  (P : PrimitiveAffineProfile block.Component block.Fibre)
  [Nontrivial block.Fibre]
/-- Exceptional decay for an arbitrary literal pair growth package after
the actual ternary layer has been prepended. -/
noncomputable def prependSignedQuotientGrowth_exceptional
    (H : ElementaryLayerJointCapacityBound
      (elementaryChart block P).p
      (QuotientGroup.mk' (E block P))
      (QuotientGroup.mk'_surjective (E block P))
      (elementaryChart block P).quotientRepresentation
      (elementaryChart block P).originalKernelChart)
    (G : PreE7DegreeTwoPairQuotientGrowthPackage
      (preE7NonPairAction w U ⧸ E block P))
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    let S := prependSignedQuotientSummedSource block P H
      G.package.envelope G.package.v G.package.action
        G.package.action_injective
    ExponentialScalarBound S.exceptionalScalar := by
  let tau : ℝ := Real.logb 2 (elementaryChart block P).p /
    (elementaryChart block P).p * H.capacity
  have htau : 0 ≤ tau := by
    dsimp [tau]
    have hlog : 0 ≤ Real.logb 2 (elementaryChart block P).p :=
      Real.logb_nonneg (by norm_num)
        (by exact_mod_cast (elementaryChart block P).p_prime.one_le)
    exact mul_nonneg (div_nonneg hlog (by positivity)) H.capacity_nonneg
  let R := G.exceptionalGrowth hcoarse
  let S := prependSignedQuotientSummedSource block P H
    G.package.envelope G.package.v G.package.action
      G.package.action_injective
  have h := rawQuadraticExceptional_fixedPrepend
    (U := U) R G.package.envelope.exceptionalRaw_nonneg
    H.coefficient_nonneg htau
  simpa only [S, PreE7DegreeTwoPairSummedSource.exceptionalScalar,
    prependSignedQuotientSummedSource, tau] using! h

/-- The weighted form of `prependSignedQuotientGrowth_exceptional`: the hot sources of the
prepended source are charged with `(b!)^s`, which the quadratic reserve absorbs. -/
noncomputable def prependSignedQuotientGrowth_orderExceptional
    (H : ElementaryLayerJointCapacityBound
      (elementaryChart block P).p
      (QuotientGroup.mk' (E block P))
      (QuotientGroup.mk'_surjective (E block P))
      (elementaryChart block P).quotientRepresentation
      (elementaryChart block P).originalKernelChart)
    (G : PreE7DegreeTwoPairQuotientGrowthPackage
      (preE7NonPairAction w U ⧸ E block P)) (s : ℕ)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    let S := prependSignedQuotientSummedSource block P H
      G.package.envelope G.package.v G.package.action
        G.package.action_injective
    ExponentialScalarBound (S.orderExceptionalScalar s) := by
  let tau : ℝ := Real.logb 2 (elementaryChart block P).p /
    (elementaryChart block P).p * H.capacity
  have htau : 0 ≤ tau := by
    dsimp [tau]
    have hlog : 0 ≤ Real.logb 2 (elementaryChart block P).p :=
      Real.logb_nonneg (by norm_num)
        (by exact_mod_cast (elementaryChart block P).p_prime.one_le)
    exact mul_nonneg (div_nonneg hlog (by positivity)) H.capacity_nonneg
  have R := rawQuadraticExceptional_factorialPow (G.exceptionalGrowth hcoarse)
    G.package.envelope.exceptionalRaw_nonneg s
  have h := rawQuadraticExceptional_fixedPrepend (U := U) R
    (fun b => mul_nonneg (by positivity) (G.package.envelope.exceptionalRaw_nonneg b))
    H.coefficient_nonneg htau
  refine ExponentialScalarBound.ofLe h ((Nat.card (preE7NonPairAction w U) : ℝ) ^ s)
    (pow_pos (by exact_mod_cast Nat.card_pos) s) ?_
  intro b _
  have hX := G.package.envelope.exceptionalRaw_nonneg b
  have hL : 0 ≤ H.coefficient * (2 : ℝ) ^ (tau * b) :=
    mul_nonneg H.coefficient_nonneg (by positivity)
  have hp := weightedQuotientNormalizedPointing_le s b w (preE7ActionNormalizer_pos w U)
  have key : (Nat.card (preE7NonPairAction w U) : ℝ) ^ s *
        weightedQuotientNormalizedPointing s b w (preE7ActionNormalizer w U) *
        ((b.factorial : ℝ) ^ s *
          ((H.coefficient * (2 : ℝ) ^ (tau * b)) * G.package.envelope.exceptionalRaw b)) ≤
      (Nat.card (preE7NonPairAction w U) : ℝ) ^ s *
        (growingQuotientNormalizedPointing b w (preE7ActionNormalizer w U) *
          ((H.coefficient * (2 : ℝ) ^ (tau * b)) *
            ((b.factorial : ℝ) ^ s * G.package.envelope.exceptionalRaw b))) := by
    calc
      _ = (Nat.card (preE7NonPairAction w U) : ℝ) ^ s *
          (weightedQuotientNormalizedPointing s b w (preE7ActionNormalizer w U) *
            ((H.coefficient * (2 : ℝ) ^ (tau * b)) *
              ((b.factorial : ℝ) ^ s * G.package.envelope.exceptionalRaw b))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hp (mul_nonneg hL (mul_nonneg (by positivity) hX)))
        (by positivity)
  exact key

/-- The raw form of `prependSignedQuotientGrowth_orderExceptional`: the raw exceptional term of
the prepended source, charged with any factorial power, decays after pointing. -/
noncomputable def prependSignedQuotientGrowth_rawExceptional
    (H : ElementaryLayerJointCapacityBound
      (elementaryChart block P).p
      (QuotientGroup.mk' (E block P))
      (QuotientGroup.mk'_surjective (E block P))
      (elementaryChart block P).quotientRepresentation
      (elementaryChart block P).originalKernelChart)
    (G : PreE7DegreeTwoPairQuotientGrowthPackage
      (preE7NonPairAction w U ⧸ E block P))
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) (t : ℕ) :
    let S := prependSignedQuotientSummedSource block P H
      G.package.envelope G.package.v G.package.action
        G.package.action_injective
    ExponentialScalarBound (fun b => growingQuotientNormalizedPointing b w
      (preE7ActionNormalizer w U) * ((b.factorial : ℝ) ^ t * S.exceptionalRaw b)) := by
  let tau : ℝ := Real.logb 2 (elementaryChart block P).p /
    (elementaryChart block P).p * H.capacity
  have htau : 0 ≤ tau := by
    dsimp [tau]
    have hlog : 0 ≤ Real.logb 2 (elementaryChart block P).p :=
      Real.logb_nonneg (by norm_num)
        (by exact_mod_cast (elementaryChart block P).p_prime.one_le)
    exact mul_nonneg (div_nonneg hlog (by positivity)) H.capacity_nonneg
  have R := rawQuadraticExceptional_factorialPow (G.exceptionalGrowth hcoarse)
    G.package.envelope.exceptionalRaw_nonneg t
  have h := rawQuadraticExceptional_fixedPrepend (U := U) R
    (fun b => mul_nonneg (by positivity) (G.package.envelope.exceptionalRaw_nonneg b))
    H.coefficient_nonneg htau
  refine ExponentialScalarBound.ofLe h 1 one_pos ?_
  intro b _
  apply le_of_eq
  simp only [prependSignedQuotientSummedSource, one_mul]
  ring

end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
