
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoY1RawEnvelope
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairSummedSource
import SymmetricSubgroupAsymptotics.OrderMoments.SummedExceptionalOrderEngine

/-!
# Weighted sources: `PrimitiveAffineDegreeTwoY1RawEnvelope`

The weighted large residual sector needs the classification sources of `PrimitiveAffineDegreeTwoY1RawEnvelope`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineDegreeTwoY1RawEnvelope`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineDegreeTwoY1RawEnvelope`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteSourceNumericalData PreE7DegreeTwoPairQuotientSummedEnvelope PreE7DegreeTwoPairQuotientSummedEnvelope.R PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.eta PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.finiteR PreE7DegreeTwoPairQuotientSummedEnvelope.groupR PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.summed PreE7DegreeTwoPairQuotientSummedEnvelope.theta PreE7DegreeTwoPairSummedSource PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_le_D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.delta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.eta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.parameters PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.summed PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.theta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.NumericalMargin PreE7DegreeTwoPairSummedSource.NumericalMargin.D PreE7DegreeTwoPairSummedSource.NumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.NumericalMargin.combinedEta PreE7DegreeTwoPairSummedSource.NumericalMargin.combined_summed PreE7DegreeTwoPairSummedSource.NumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.NumericalMargin.delta PreE7DegreeTwoPairSummedSource.NumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.NumericalMargin.parameters PreE7DegreeTwoPairSummedSource.NumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.NumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.R PreE7DegreeTwoPairSummedSource.action PreE7DegreeTwoPairSummedSource.action_injective PreE7DegreeTwoPairSummedSource.coldCoefficient PreE7DegreeTwoPairSummedSource.eta PreE7DegreeTwoPairSummedSource.exceptionalRaw PreE7DegreeTwoPairSummedSource.exceptionalScalar PreE7DegreeTwoPairSummedSource.finiteR PreE7DegreeTwoPairSummedSource.groupR PreE7DegreeTwoPairSummedSource.mainCoefficient PreE7DegreeTwoPairSummedSource.summed PreE7DegreeTwoPairSummedSource.theta PreE7DegreeTwoPairSummedSource.toResidualChoice PreE7DegreeTwoPairSummedSource.toResidualChoiceAdditive PreE7DegreeTwoPairSummedSource.v PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleDirectCompleteSourceData PreE7SmallAdditiveData PreE7Y1ActionCertificate.quotientSummedEnvelope
namespace PreE7Y1ActionCertificate
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7Y1ActionCertificate hiding quotientSummedEnvelope
variable {w : ℕ} {U : PreE7NonPairActionClass w}
  (S : PreE7Y1SourceData w U)
/-- The exact source-summed package underlying the Y1 owner.  Its comparator
is the trivial group, whose complete quotient weight is one on every
source; hence the cold source count is the ordinary subgroup count. -/
noncomputable def quotientSummedEnvelope
    (lit : PreE7CharacterLiterature) :
    PreE7DegreeTwoPairQuotientSummedEnvelope
      (preE7NonPairAction w U) where
  R := PUnit
  mainCoefficient := 0
  coldCoefficient := rawColdCoefficient S
  eta := 0
  theta := 153 / 200
  mainCoefficient_nonneg := le_rfl
  coldCoefficient_nonneg := rawColdCoefficient_nonneg S
  exceptionalRaw := rawExceptional (w := w) (U := U)
  exceptionalRaw_nonneg := rawExceptional_nonneg (w := w) (U := U)
  summed := fun b => by
    have h := S.summedSource_le lit b (fun _ => True)
    have hleft :
        (∑ J : Subgroup (Equiv.Perm (Fin b)),
          completeQuotientWeight
            (R := preE7NonPairAction w U) J) =
        ∑ J : Subgroup (Equiv.Perm (Fin b)),
          fusionCompleteSourceSum
            (preE7NonPairAction w U) (fun _ => True) J := by
      apply Finset.sum_congr rfl
      intro J _
      exact (completeSource_true_eq_completeQuotientWeight
        (w := w) (U := U) b J).symm
    rw [hleft]
    apply h.trans_eq
    simp only [zero_mul, zero_add,
      completeQuotientWeight_eq_one_of_subsingleton,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_eq_nat_card, subgroupCount,
      rawColdCoefficient, rawExceptional]
    ring
  weightedSummed := fun b W => by
    have hleft :
        (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
          completeQuotientWeight (R := preE7NonPairAction w U) J) =
        ∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
          fusionCompleteSourceSum (preE7NonPairAction w U) (fun _ => True) J := by
      apply Finset.sum_congr rfl
      intro J _
      rw [completeSource_true_eq_completeQuotientWeight (w := w) (U := U) b J]
    rw [hleft]
    refine (_root_.SymmetricSubgroupAsymptotics.OrderMoments.SourceWeight.sum_mul_le_of_hot_cold W
      (fun J => fusionCompleteSourceSum (preE7NonPairAction w U) (fun _ => True) J)
      (fun _ => rawColdCoefficient S b * (2 : ℝ) ^ ((153 / 200 : ℝ) * b))
      (IndexThreeRankHot (51 / 200)) (rawExceptional (w := w) (U := U) b)
      (fun J => fusionCompleteSourceSum_nonneg _ _ J)
      (fun _ => mul_nonneg (rawColdCoefficient_nonneg S b) (by positivity))
      (fun J hJ => S.completeSource_cold lit (fun _ => True) J hJ) ?_).trans_eq ?_
    · refine (Finset.sum_le_sum (fun J _ => S.completeSource_full (fun _ => True) J)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      unfold rawExceptional
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (indexThreeRankHot_card_le (51 / 200) b).trans
        (mul_le_mul_of_nonneg_left (binaryRankHot51_card_le b) (Nat.cast_nonneg _))
    · simp only [zero_mul, zero_add]

end PreE7Y1ActionCertificate
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
