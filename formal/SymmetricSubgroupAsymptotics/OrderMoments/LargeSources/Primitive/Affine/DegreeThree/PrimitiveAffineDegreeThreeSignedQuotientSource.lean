
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeThree.PrimitiveAffineDegreeThreeSignedQuotientSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairSummedSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.RelativeCompleteSourcePreE7Bridge
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.RelativeCompleteSourceEnvelope

/-!
# Weighted sources: `PrimitiveAffineDegreeThreeSignedQuotientSource`

The weighted large residual sector needs the classification sources of `PrimitiveAffineDegreeThreeSignedQuotientSource`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineDegreeThreeSignedQuotientSource`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineDegreeThreeSignedQuotientSource`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7DegreeTwoPairQuotientSummedEnvelope PreE7DegreeTwoPairQuotientSummedEnvelope.R PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.eta PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.finiteR PreE7DegreeTwoPairQuotientSummedEnvelope.groupR PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.summed PreE7DegreeTwoPairQuotientSummedEnvelope.theta PreE7DegreeTwoPairSummedSource PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_le_D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.delta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.eta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.parameters PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.summed PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.theta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.NumericalMargin PreE7DegreeTwoPairSummedSource.NumericalMargin.D PreE7DegreeTwoPairSummedSource.NumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.NumericalMargin.combinedEta PreE7DegreeTwoPairSummedSource.NumericalMargin.combined_summed PreE7DegreeTwoPairSummedSource.NumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.NumericalMargin.delta PreE7DegreeTwoPairSummedSource.NumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.NumericalMargin.parameters PreE7DegreeTwoPairSummedSource.NumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.NumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.R PreE7DegreeTwoPairSummedSource.action PreE7DegreeTwoPairSummedSource.action_injective PreE7DegreeTwoPairSummedSource.coldCoefficient PreE7DegreeTwoPairSummedSource.eta PreE7DegreeTwoPairSummedSource.exceptionalRaw PreE7DegreeTwoPairSummedSource.exceptionalScalar PreE7DegreeTwoPairSummedSource.finiteR PreE7DegreeTwoPairSummedSource.groupR PreE7DegreeTwoPairSummedSource.mainCoefficient PreE7DegreeTwoPairSummedSource.summed PreE7DegreeTwoPairSummedSource.theta PreE7DegreeTwoPairSummedSource.toResidualChoice PreE7DegreeTwoPairSummedSource.toResidualChoiceAdditive PreE7DegreeTwoPairSummedSource.v PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PrimitiveAffineCyclicSource.toRankTailOwnerSource PrimitiveAffineDegreeNineCentralSource.toRankTailOwnerSource PrimitiveAffineDegreeTwentyFiveCentralSource.toRankTailOwnerSource PrimitiveAffineDimensionOrderTailSource.toRankTailOwnerSource PrimitiveAffineImprimitiveBlockTransfer.ComponentSource PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientSourceData PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientSourceData.source PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData.source PrimitiveAffineImprimitiveBlockTransfer.degreeFiveFourTranslationSource PrimitiveAffineImprimitiveBlockTransfer.degreeThreeEightTranslationSource PrimitiveAffineImprimitiveBlockTransfer.prependSignedQuotientSummedSource PrimitiveAffineImprimitiveBlockTransfer.translationLayerSource PrimitiveAffineImprimitiveBlockTransfer.translationLayerSourceOver PrimitiveAffineMediumOddSource.primitiveAffineMediumOdd_rankTailOwnerSourceData PrimitiveAffineMediumOddSource.source121 PrimitiveAffineMediumOddSource.source125 PrimitiveAffineMediumOddSource.source169 PrimitiveAffineMediumOddSource.source243 PrimitiveAffineMediumOddSource.source289 PrimitiveAffineNonsolubleSource.rankTailOwnerSourceDataOfMargin PrimitiveAffineOrderTailSource.toRankTailOwnerSource PrimitiveAffinePrimeDegreeSource.cyclicOwner PrimitiveAffineSolubleOddOrderSource.toRankTailOwnerSource PrimitiveAffineSolubleSource.toRankTailOwnerSource RelativeCompleteSourceEnvelope.toRankTailSourceOrYonedaTopOfMargin preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop primitiveAffineEvenSoluble_rankTailOwnerSourceData primitiveAffineLarge_rankTailOwnerSourceData primitiveAffinePrimeDegree_rankTailOwnerSourceData primitiveAffineSolubleSmallCentral_rankTailOwnerSourceData
namespace PrimitiveAffineImprimitiveBlockTransfer
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer hiding ComponentSource DegreeThreeSignedQuotientSourceData DegreeThreeSignedQuotientSourceData.source PreE7PrimitiveAffineImprimitiveComponentSourceData PreE7PrimitiveAffineImprimitiveComponentSourceData.source degreeFiveFourTranslationSource degreeThreeEightTranslationSource prependSignedQuotientSummedSource translationLayerSource translationLayerSourceOver
variable {w : ℕ} {U : PreE7NonPairActionClass w}
  {basePoint : Fin w}
  (block : OriginalMinimalBlock
    (A := preE7NonPairAction w U) basePoint)
  (P : PrimitiveAffineProfile block.Component block.Fibre)
  [Nontrivial block.Fibre]
/-- Construction-facing source composition.  All group theory is in the
literal elementary step above.  The argument `M` contains only the combined
numerical margin and the finite coefficient estimate, so degree-specific
pair-source files can discharge it without rebuilding the transfer. -/
noncomputable def translationLayerSourceOver
    (H : ElementaryLayerJointCapacityBound
      (elementaryChart block P).p
      (QuotientGroup.mk' (E block P))
      (QuotientGroup.mk'_surjective (E block P))
      (elementaryChart block P).quotientRepresentation
      (elementaryChart block P).originalKernelChart)
    (Q : RelativeCompleteSourceEnvelope
      (preE7NonPairAction w U ⧸ E block P))
    (M : RelativeCompleteSourceEnvelope.PreE7Margin
      (translationLayerEnvelopeOver block P H Q)) :
    PreE7RankTailSourceOrYonedaTopData w U :=
  RelativeCompleteSourceEnvelope.toRankTailSourceOrYonedaTopOfMargin
    .acert (translationLayerEnvelopeOver block P H Q) M

/-- The weighted form of `translationLayer_summedSource_le`: the layer bound holds for every
source, so it survives any source weight. -/
theorem translationLayer_orderSummedSource_le
    (H : ElementaryLayerJointCapacityBound
      (elementaryChart block P).p
      (QuotientGroup.mk' (E block P))
      (QuotientGroup.mk'_surjective (E block P))
      (elementaryChart block P).quotientRepresentation
      (elementaryChart block P).originalKernelChart)
    (b : ℕ) (W : SourceWeight b)
    (source : Subgroup
      (preE7NonPairAction w U × Equiv.Perm (Fin b)) → Prop) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * fusionCompleteSourceSum (preE7NonPairAction w U) source J) ≤
      H.coefficient *
        (2 : ℝ) ^
          ((Real.logb 2 (elementaryChart block P).p /
              (elementaryChart block P).p * H.capacity) * b) *
        (∑ J : Subgroup (Equiv.Perm (Fin b)),
          W.weight J * completeQuotientWeight
            (R := preE7NonPairAction w U ⧸ E block P) J) := by
  let Q := RelativeCompleteSourceEnvelope.identity
    (preE7NonPairAction w U ⧸ E block P)
    (quotientDegree block) (quotientAction block P)
    (quotientAction_injective block P)
  let T := translationLayerEnvelopeOver block P H Q
  have hpoint : ∀ J : Subgroup (Equiv.Perm (Fin b)),
      fusionCompleteSourceSum (preE7NonPairAction w U) source J ≤
        H.coefficient *
          (2 : ℝ) ^
            ((Real.logb 2 (elementaryChart block P).p /
                (elementaryChart block P).p * H.capacity) * b) *
          completeQuotientWeight
            (R := preE7NonPairAction w U ⧸ E block P) J := by
    intro J
    calc
      fusionCompleteSourceSum (preE7NonPairAction w U) source J ≤
          completeQuotientWeight (R := preE7NonPairAction w U) J := by
        unfold fusionCompleteSourceSum completeQuotientWeight
          completeQuotientCount
        rw [Nat.cast_sum]
        convert Finset.sum_le_sum (s := Finset.univ) (fun N _ =>
          fusionSurvivingEpiCount_le_groupEpimorphism_card
            (preE7NonPairAction w U) source N J) using 1 <;>
          congr 1 <;> ext N <;> simp
      _ ≤ T.coefficient b * (2 : ℝ) ^ (T.eta * b) *
          completeQuotientWeight (R := T.R) J := T.bound b J
      _ = H.coefficient *
          (2 : ℝ) ^
            ((Real.logb 2 (elementaryChart block P).p /
                (elementaryChart block P).p * H.capacity) * b) *
          completeQuotientWeight
            (R := preE7NonPairAction w U ⧸ E block P) J := by
        simp only [T, Q, translationLayerEnvelopeOver,
          RelativeCompleteSourceEnvelope.elementaryStep,
          RelativeCompleteSourceEnvelope.identity, mul_one, add_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro J _
  calc
    W.weight J * fusionCompleteSourceSum (preE7NonPairAction w U) source J ≤
        W.weight J * (H.coefficient *
          (2 : ℝ) ^
            ((Real.logb 2 (elementaryChart block P).p /
                (elementaryChart block P).p * H.capacity) * b) *
          completeQuotientWeight
            (R := preE7NonPairAction w U ⧸ E block P) J) :=
      mul_le_mul_of_nonneg_left (hpoint J) (W.weight_nonneg J)
    _ = _ := by ring

/-- Prepend the literal ternary layer to a raw correlated source on its
signed quotient.  Both cold and main exponents receive the *same* retained
ternary cost, and the hot scalar is multiplied by that cost only once.
This is the source-level operation needed by the central-product pair rows;
physical pointing has not yet occurred. -/
noncomputable def prependSignedQuotientSummedSource
    (H : ElementaryLayerJointCapacityBound
      (elementaryChart block P).p
      (QuotientGroup.mk' (E block P))
      (QuotientGroup.mk'_surjective (E block P))
      (elementaryChart block P).quotientRepresentation
      (elementaryChart block P).originalKernelChart)
    (S : PreE7DegreeTwoPairQuotientSummedEnvelope
      (preE7NonPairAction w U ⧸ E block P))
    (v : ℕ) (action : S.R →* Equiv.Perm (Fin v))
    (action_injective : Function.Injective action) :
    PreE7DegreeTwoPairSummedSource w U := by
  let tau : ℝ := Real.logb 2 (elementaryChart block P).p /
    (elementaryChart block P).p * H.capacity
  refine
    { R := S.R
      groupR := S.groupR
      finiteR := S.finiteR
      v := v
      action := action
      action_injective := action_injective
      mainCoefficient := H.coefficient * S.mainCoefficient
      coldCoefficient := fun b ↦ H.coefficient * S.coldCoefficient b
      eta := tau + S.eta
      theta := tau + S.theta
      mainCoefficient_nonneg :=
        mul_nonneg H.coefficient_nonneg S.mainCoefficient_nonneg
      coldCoefficient_nonneg := fun b ↦
        mul_nonneg H.coefficient_nonneg (S.coldCoefficient_nonneg b)
      exceptionalRaw := fun b ↦
        (H.coefficient * (2 : ℝ) ^ (tau * b)) * S.exceptionalRaw b
      exceptionalRaw_nonneg := fun b ↦
        mul_nonneg
          (mul_nonneg H.coefficient_nonneg (by positivity))
          (S.exceptionalRaw_nonneg b)
      summed := ?_
      weightedSummed := ?_ }
  · intro b source
    let L : ℝ := H.coefficient * (2 : ℝ) ^ (tau * b)
    have hLayer := translationLayer_summedSource_le block P H b source
    have hTop := S.summed b
    have hL : 0 ≤ L :=
      mul_nonneg H.coefficient_nonneg (by positivity)
    calc
      (∑ J : Subgroup (Equiv.Perm (Fin b)),
          fusionCompleteSourceSum (preE7NonPairAction w U) source J) ≤
          L * (∑ J : Subgroup (Equiv.Perm (Fin b)),
            completeQuotientWeight
              (R := preE7NonPairAction w U ⧸ E block P) J) := by
        simpa only [L, tau] using! hLayer
      _ ≤ L * ((∑ J : Subgroup (Equiv.Perm (Fin b)),
            ((S.mainCoefficient * (2 : ℝ) ^ (S.eta * b)) *
                completeQuotientWeight (R := S.R) J +
              S.coldCoefficient b * (2 : ℝ) ^ (S.theta * b))) +
            S.exceptionalRaw b) :=
        mul_le_mul_of_nonneg_left hTop hL
      _ = ((∑ J : Subgroup (Equiv.Perm (Fin b)),
            (((H.coefficient * S.mainCoefficient) *
                (2 : ℝ) ^ ((tau + S.eta) * b)) *
                  completeQuotientWeight (R := S.R) J +
              (H.coefficient * S.coldCoefficient b) *
                (2 : ℝ) ^ ((tau + S.theta) * b))) +
            (H.coefficient * (2 : ℝ) ^ (tau * b)) *
              S.exceptionalRaw b) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro J _
        rw [mul_add,
          show (tau + S.eta) * (b : ℝ) = tau * b + S.eta * b by ring,
          show (tau + S.theta) * (b : ℝ) = tau * b + S.theta * b by ring,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        dsimp only [L]
        ring
  · intro b source W
    let L : ℝ := H.coefficient * (2 : ℝ) ^ (tau * b)
    have hLayer := translationLayer_orderSummedSource_le block P H b W source
    have hTop := S.weightedSummed b W
    have hL : 0 ≤ L :=
      mul_nonneg H.coefficient_nonneg (by positivity)
    calc
      (∑ J : Subgroup (Equiv.Perm (Fin b)),
          W.weight J *
            fusionCompleteSourceSum (preE7NonPairAction w U) source J) ≤
          L * (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
            completeQuotientWeight
              (R := preE7NonPairAction w U ⧸ E block P) J) := by
        simpa only [L, tau] using! hLayer
      _ ≤ L * ((∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
            ((S.mainCoefficient * (2 : ℝ) ^ (S.eta * b)) *
                completeQuotientWeight (R := S.R) J +
              S.coldCoefficient b * (2 : ℝ) ^ (S.theta * b))) +
            W.bound * S.exceptionalRaw b) :=
        mul_le_mul_of_nonneg_left hTop hL
      _ = ((∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
            (((H.coefficient * S.mainCoefficient) *
                (2 : ℝ) ^ ((tau + S.eta) * b)) *
                  completeQuotientWeight (R := S.R) J +
              (H.coefficient * S.coldCoefficient b) *
                (2 : ℝ) ^ ((tau + S.theta) * b))) +
            W.bound * ((H.coefficient * (2 : ℝ) ^ (tau * b)) *
              S.exceptionalRaw b)) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl
          intro J _
          rw [show (tau + S.eta) * (b : ℝ) = tau * b + S.eta * b by ring,
            show (tau + S.theta) * (b : ℝ) = tau * b + S.theta * b by ring,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          dsimp only [L]
          ring
        · dsimp only [L]
          ring

/-- The old type `DegreeThreeSignedQuotientSourceData`. Its weighted methods live in this namespace. -/
abbrev DegreeThreeSignedQuotientSourceData := @_root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientSourceData

namespace DegreeThreeSignedQuotientSourceData
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientSourceData hiding source
variable
  {H : ElementaryLayerJointCapacityBound
    (elementaryChart block P).p
    (QuotientGroup.mk' (E block P))
    (QuotientGroup.mk'_surjective (E block P))
    (elementaryChart block P).quotientRepresentation
    (elementaryChart block P).originalKernelChart}
/-- Final ambient source obtained without changing the action label or the
physical weight. -/
noncomputable def source
    (D : DegreeThreeSignedQuotientSourceData block P H) :
    PreE7RankTailSourceOrYonedaTopData w U :=
  translationLayerSourceOver block P H D.quotientEnvelope D.ambientMargin

end DegreeThreeSignedQuotientSourceData
end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
