
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoCentralProductLiteralEnvelope
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoCentralProductSummed
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairSummedSource
import SymmetricSubgroupAsymptotics.OrderMoments.SummedExceptionalOrderEngine

/-!
# Weighted sources: `PrimitiveAffineDegreeTwoCentralProductLiteralEnvelope`

The weighted large residual sector needs the classification sources of `PrimitiveAffineDegreeTwoCentralProductLiteralEnvelope`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineDegreeTwoCentralProductLiteralEnvelope`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineDegreeTwoCentralProductLiteralEnvelope`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CentralProductRankTailData PreE7CentralProductRankTailData.quotientSummedEnvelope PreE7CompleteSourceNumericalData PreE7DegreeSixCentralProductSource PreE7DegreeTwoPairQuotientSummedEnvelope PreE7DegreeTwoPairQuotientSummedEnvelope.R PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.eta PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.finiteR PreE7DegreeTwoPairQuotientSummedEnvelope.groupR PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.summed PreE7DegreeTwoPairQuotientSummedEnvelope.theta PreE7DegreeTwoPairSummedSource PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_le_D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.delta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.eta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.parameters PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.summed PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.theta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.NumericalMargin PreE7DegreeTwoPairSummedSource.NumericalMargin.D PreE7DegreeTwoPairSummedSource.NumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.NumericalMargin.combinedEta PreE7DegreeTwoPairSummedSource.NumericalMargin.combined_summed PreE7DegreeTwoPairSummedSource.NumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.NumericalMargin.delta PreE7DegreeTwoPairSummedSource.NumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.NumericalMargin.parameters PreE7DegreeTwoPairSummedSource.NumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.NumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.R PreE7DegreeTwoPairSummedSource.action PreE7DegreeTwoPairSummedSource.action_injective PreE7DegreeTwoPairSummedSource.coldCoefficient PreE7DegreeTwoPairSummedSource.eta PreE7DegreeTwoPairSummedSource.exceptionalRaw PreE7DegreeTwoPairSummedSource.exceptionalScalar PreE7DegreeTwoPairSummedSource.finiteR PreE7DegreeTwoPairSummedSource.groupR PreE7DegreeTwoPairSummedSource.mainCoefficient PreE7DegreeTwoPairSummedSource.summed PreE7DegreeTwoPairSummedSource.theta PreE7DegreeTwoPairSummedSource.toResidualChoice PreE7DegreeTwoPairSummedSource.toResidualChoiceAdditive PreE7DegreeTwoPairSummedSource.v PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleDirectCompleteSourceData PreE7SmallAdditiveData
namespace PreE7CentralProductRankTailData
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7CentralProductRankTailData hiding quotientSummedEnvelope
variable {Q : Type} [Group Q] [Finite Q]
  (D : PreE7CentralProductRankTailData Q)
/-- Public action-free envelope requested by the degree-three prepend. -/
noncomputable def quotientSummedEnvelope :
    PreE7DegreeTwoPairQuotientSummedEnvelope Q where
  R := Q ⧸ D.E
  mainCoefficient := normalCount D
  coldCoefficient := fun _ => normalCount D * D.lowerConstant
  eta := 0
  theta := 3 / 5
  mainCoefficient_nonneg := normalCount_nonneg D
  coldCoefficient_nonneg := fun _ =>
    mul_nonneg (normalCount_nonneg D) D.lowerConstant_nonneg
  exceptionalRaw := D.literalExceptionalEnvelope
  exceptionalRaw_nonneg := D.literalExceptionalEnvelope_nonneg
  summed := fun b => by
    exact (D.literalSummedCompleteWeight_le b).trans
      (by
        let S : ℝ := ∑ J : Subgroup (Equiv.Perm (Fin b)),
          (normalCount D * completeQuotientWeight (R := Q ⧸ D.E) J +
            (normalCount D * D.lowerConstant) *
              (2 : ℝ) ^ ((3 / 5 : ℝ) * b))
        let T : ℝ := normalCount D * ((Nat.factorial b : ℕ) : ℝ) ^ 16 *
          ((1 + Nat.factorial b) *
            ((2 : ℝ) ^
                (-((rankTail51Tilt b : ℝ) * (51 / 200) * b)) *
              (subgroupCount (b + 2 * rankTail51Tilt b) : ℝ)))
        have h : T + S ≤ D.literalExceptionalEnvelope b + S :=
          add_le_add_left (D.literalExceptionalTerm_le_envelope b) S
        have h' : S + T ≤ S + D.literalExceptionalEnvelope b := by
          calc
            S + T = T + S := add_comm _ _
            _ ≤ D.literalExceptionalEnvelope b + S := h
            _ = S + D.literalExceptionalEnvelope b := add_comm _ _
        simpa only [S, T, zero_mul, Real.rpow_zero, one_mul, mul_one] using! h')
  weightedSummed := fun b W => by
    have h := _root_.SymmetricSubgroupAsymptotics.OrderMoments.SourceWeight.sum_mul_le_of_hot_cold W
      (fun J => completeQuotientWeight (R := Q) J)
      (fun J => normalCount D * completeQuotientWeight (R := Q ⧸ D.E) J +
        (normalCount D * D.lowerConstant) * (2 : ℝ) ^ ((3 / 5 : ℝ) * b))
      (CentralProductRankHot b) (D.literalExceptionalEnvelope b)
      (fun J => completeQuotientWeight_nonneg J)
      (fun J => add_nonneg
        (mul_nonneg (normalCount_nonneg D) (completeQuotientWeight_nonneg J))
        (mul_nonneg (mul_nonneg (normalCount_nonneg D) D.lowerConstant_nonneg)
          (by positivity)))
      (fun J hJ => D.completeWeight_cold b J hJ) ?_
    · simpa only [zero_mul, Real.rpow_zero, mul_one] using! h
    · refine (Finset.sum_le_sum (fun J _ => D.completeWeight_full b J)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine (le_of_eq (mul_comm _ _)).trans ?_
      exact (mul_le_mul_of_nonneg_left (centralProductRankHot_card_le b)
        (mul_nonneg (normalCount_nonneg D) (by positivity))).trans
        (D.literalExceptionalTerm_le_envelope b)

end PreE7CentralProductRankTailData
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
