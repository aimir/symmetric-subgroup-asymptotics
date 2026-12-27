
import SymmetricSubgroupAsymptotics.Binary.BinaryElementaryActualComparatorSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairSummedSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Binary.BinaryRankTailOrderExceptional
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Binary.BinaryElementaryCompleteMomentLift

/-!
# The weighted binary elementary comparator source

The weighted forms of `BinaryElementaryActualComparatorSource.envelope` and
`BinaryElementaryActualComparatorSource.data`. The complete moment of the original group is
weighted through `BinaryElementaryCompleteMomentLift.complete_orderMoment_le`
(`order_moment_bound`). The hot rank tail gains the factor `(b!)^s`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.BinaryElementaryActualComparatorSource
open _root_.SymmetricSubgroupAsymptotics.BinaryElementaryActualComparatorSource hiding data envelope
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteSourceNumericalData PreE7DegreeTwoPairQuotientSummedEnvelope PreE7DegreeTwoPairQuotientSummedEnvelope.R PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.eta PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.finiteR PreE7DegreeTwoPairQuotientSummedEnvelope.groupR PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.summed PreE7DegreeTwoPairQuotientSummedEnvelope.theta PreE7DegreeTwoPairSummedSource PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_le_D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.delta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.eta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.parameters PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.summed PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.theta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.NumericalMargin PreE7DegreeTwoPairSummedSource.NumericalMargin.D PreE7DegreeTwoPairSummedSource.NumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.NumericalMargin.combinedEta PreE7DegreeTwoPairSummedSource.NumericalMargin.combined_summed PreE7DegreeTwoPairSummedSource.NumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.NumericalMargin.delta PreE7DegreeTwoPairSummedSource.NumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.NumericalMargin.parameters PreE7DegreeTwoPairSummedSource.NumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.NumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.R PreE7DegreeTwoPairSummedSource.action PreE7DegreeTwoPairSummedSource.action_injective PreE7DegreeTwoPairSummedSource.coldCoefficient PreE7DegreeTwoPairSummedSource.eta PreE7DegreeTwoPairSummedSource.exceptionalRaw PreE7DegreeTwoPairSummedSource.exceptionalScalar PreE7DegreeTwoPairSummedSource.finiteR PreE7DegreeTwoPairSummedSource.groupR PreE7DegreeTwoPairSummedSource.mainCoefficient PreE7DegreeTwoPairSummedSource.summed PreE7DegreeTwoPairSummedSource.theta PreE7DegreeTwoPairSummedSource.toResidualChoice PreE7DegreeTwoPairSummedSource.toResidualChoiceAdditive PreE7DegreeTwoPairSummedSource.v PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleDirectCompleteSourceData PreE7SmallAdditiveData
open _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu
variable {G B : Type} [Group G] [Finite G] [Group B] [Finite B]
    (pi : G →* B) (hpi : Function.Surjective pi)
    (A : Rep.{0} (ZMod 2) B) (E : OriginalKernelModuleChart pi A)
    {c : ℕ} (hu : UniformSubrepresentationGeneratorBound A.ρ.dual c)
    (m t : ℕ) (hG : Nat.card G ≤ 2^m) (hB : Nat.card B ≤ 2^t)
include pi hpi E hu hG hB in
/-- The weighted form of `moment_bound`. -/
theorem order_moment_bound (b : ℕ) (W : SourceWeight b) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J * completeQuotientWeight (R := G) J) ≤
      W.bound * BinaryKernelRankTailNumerics.raw ((2 : ℝ)^(m*m)) (m+2^t) b+
        ((2 : ℝ)^(m*m+m*t)*(2 : ℝ)^(((51/200 : ℝ)*c)*b))*
          ∑ J : Subgroup (Equiv.Perm (Fin b)),
            W.weight J * completeQuotientWeight (R := B) J := by
  have hN : (Nat.card {N : Subgroup G // N.Normal} : ℝ) ≤ (2 : ℝ)^(m*m) := by
    exact_mod_cast normalSubgroup_card_le_two_pow_sq m hG
  have hh := BinaryElementaryCompleteMomentLift.complete_orderMoment_le
    pi hpi A E hu m t hG hB b W
  apply hh.trans
  have hz : 0 ≤ ∑ J : Subgroup (Equiv.Perm (Fin b)),
      W.weight J * completeQuotientWeight (R := B) J :=
    Finset.sum_nonneg (fun J _ => mul_nonneg (W.weight_nonneg J) (completeQuotientWeight_nonneg J))
  have hraw : 0 ≤ BinaryKernelRankTailNumerics.raw 1 (m+2^t) b := by
    unfold BinaryKernelRankTailNumerics.raw
    positivity
  calc
    _ ≤ (2 : ℝ)^(m*m)*(W.bound * BinaryKernelRankTailNumerics.raw 1 (m+2^t) b+
        ((2 : ℝ)^(m*t)*(2 : ℝ)^(((51/200 : ℝ)*c)*b))*
          ∑ J : Subgroup (Equiv.Perm (Fin b)),
            W.weight J * completeQuotientWeight (R := B) J) := by
      apply mul_le_mul_of_nonneg_right hN
      exact add_nonneg (mul_nonneg W.bound_nonneg hraw) (mul_nonneg (by positivity) hz)
    _ = _ := by
      unfold BinaryKernelRankTailNumerics.raw
      rw [pow_add]
      ring

include pi hpi E hu hG hB in
/-- Before physical pointing this is a full quotient envelope for the
original group itself, with no predicate or optimized normal-axis choice. -/
def envelope : PreE7DegreeTwoPairQuotientSummedEnvelope G where
  R := B
  mainCoefficient := (2 : ℝ)^(m*m+m*t)
  coldCoefficient := fun _ => 0
  eta := (51/200 : ℝ)*c
  theta := 0
  mainCoefficient_nonneg := pow_nonneg (by norm_num) _
  coldCoefficient_nonneg := fun _ => le_rfl
  exceptionalRaw := BinaryKernelRankTailNumerics.raw ((2 : ℝ)^(m*m)) (m+2^t)
  exceptionalRaw_nonneg := by
    intro b
    unfold BinaryKernelRankTailNumerics.raw
    exact mul_nonneg
      (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (Nat.cast_nonneg _) _))
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
  summed := by
    intro b
    apply (moment_bound pi hpi A E hu m t hG hB b).trans_eq
    simp only [zero_mul,add_zero,←Finset.mul_sum]
    ring
  weightedSummed := by
    intro b W
    exact weightedSummed_of_main W _ _ _ _ (order_moment_bound pi hpi A E hu m t hG hB b W)

end BinaryElementaryActualComparatorSource
namespace BinaryElementaryActualComparatorSource
open _root_.SymmetricSubgroupAsymptotics.BinaryElementaryActualComparatorSource hiding data envelope
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteSourceNumericalData PreE7DegreeTwoPairQuotientSummedEnvelope PreE7DegreeTwoPairQuotientSummedEnvelope.R PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.eta PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.finiteR PreE7DegreeTwoPairQuotientSummedEnvelope.groupR PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.summed PreE7DegreeTwoPairQuotientSummedEnvelope.theta PreE7DegreeTwoPairSummedSource PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_le_D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.delta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.eta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.parameters PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.summed PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.theta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.NumericalMargin PreE7DegreeTwoPairSummedSource.NumericalMargin.D PreE7DegreeTwoPairSummedSource.NumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.NumericalMargin.combinedEta PreE7DegreeTwoPairSummedSource.NumericalMargin.combined_summed PreE7DegreeTwoPairSummedSource.NumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.NumericalMargin.delta PreE7DegreeTwoPairSummedSource.NumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.NumericalMargin.parameters PreE7DegreeTwoPairSummedSource.NumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.NumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.R PreE7DegreeTwoPairSummedSource.action PreE7DegreeTwoPairSummedSource.action_injective PreE7DegreeTwoPairSummedSource.coldCoefficient PreE7DegreeTwoPairSummedSource.eta PreE7DegreeTwoPairSummedSource.exceptionalRaw PreE7DegreeTwoPairSummedSource.exceptionalScalar PreE7DegreeTwoPairSummedSource.finiteR PreE7DegreeTwoPairSummedSource.groupR PreE7DegreeTwoPairSummedSource.mainCoefficient PreE7DegreeTwoPairSummedSource.summed PreE7DegreeTwoPairSummedSource.theta PreE7DegreeTwoPairSummedSource.toResidualChoice PreE7DegreeTwoPairSummedSource.toResidualChoiceAdditive PreE7DegreeTwoPairSummedSource.v PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleDirectCompleteSourceData PreE7SmallAdditiveData
open _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu
variable {w : ℕ} {U : PreE7NonPairActionClass w}
    {B : Type} [Group B] [Finite B]
    (pi : preE7NonPairAction w U →* B) (hpi : Function.Surjective pi)
    (A : Rep.{0} (ZMod 2) B) (E : OriginalKernelModuleChart pi A)
    {c : ℕ} (hu : UniformSubrepresentationGeneratorBound A.ρ.dual c)
    (m t : ℕ) (hG : Nat.card (preE7NonPairAction w U) ≤ 2^m)
    (hB : Nat.card B ≤ 2^t)
    (v : ℕ) (action : B →* Equiv.Perm (Fin v))
    (hfaithful : Function.Injective action)
include pi hpi E hu hG hB in
/-- Every physical fusion predicate is bounded on its ORIGINAL action and
its ORIGINAL normal denominators by the same complete actual comparator. -/
def data : PreE7DegreeTwoPairSummedSource w U where
  R := B
  v := v
  action := action
  action_injective := hfaithful
  mainCoefficient := (2 : ℝ)^(m*m+m*t)
  coldCoefficient := fun _ => 0
  eta := (51/200 : ℝ)*c
  theta := 0
  mainCoefficient_nonneg := pow_nonneg (by norm_num) _
  coldCoefficient_nonneg := fun _ => le_rfl
  exceptionalRaw := BinaryKernelRankTailNumerics.raw ((2 : ℝ)^(m*m)) (m+2^t)
  exceptionalRaw_nonneg := (envelope pi hpi A E hu m t hG hB).exceptionalRaw_nonneg
  summed := by
    intro b P
    have hphysical :
        (∑ J : Subgroup (Equiv.Perm (Fin b)),fusionCompleteSourceSum (preE7NonPairAction w U) P J) ≤
        ∑ J : Subgroup (Equiv.Perm (Fin b)),completeQuotientWeight (R := preE7NonPairAction w U) J := by
      apply Finset.sum_le_sum
      intro J _
      unfold fusionCompleteSourceSum completeQuotientWeight completeQuotientCount
      rw [Nat.cast_sum]
      convert Finset.sum_le_sum (s := Finset.univ) (fun N _ =>
        fusionSurvivingEpiCount_le_groupEpimorphism_card (preE7NonPairAction w U) P N J)
    exact hphysical.trans ((envelope pi hpi A E hu m t hG hB).summed b)
  weightedSummed := by
    intro b P W
    have hphysical :
        (∑ J : Subgroup (Equiv.Perm (Fin b)),
          W.weight J * fusionCompleteSourceSum (preE7NonPairAction w U) P J) ≤
        ∑ J : Subgroup (Equiv.Perm (Fin b)),
          W.weight J * completeQuotientWeight (R := preE7NonPairAction w U) J := by
      apply Finset.sum_le_sum
      intro J _
      apply mul_le_mul_of_nonneg_left _ (W.weight_nonneg J)
      unfold fusionCompleteSourceSum completeQuotientWeight completeQuotientCount
      rw [Nat.cast_sum]
      convert Finset.sum_le_sum (s := Finset.univ) (fun N _ =>
        fusionSurvivingEpiCount_le_groupEpimorphism_card (preE7NonPairAction w U) P N J)
    exact hphysical.trans ((envelope pi hpi A E hu m t hG hB).weightedSummed b W)

end BinaryElementaryActualComparatorSource
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
