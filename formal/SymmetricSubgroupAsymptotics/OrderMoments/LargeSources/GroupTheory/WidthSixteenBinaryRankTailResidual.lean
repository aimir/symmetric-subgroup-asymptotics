
import SymmetricSubgroupAsymptotics.GroupTheory.WidthSixteenBinaryRankTailResidual
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairSummedSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Binary.BinaryRankTailOrderExceptional

/-!
# Weighted sources: `WidthSixteenBinaryRankTailResidual`

The weighted large residual sector needs the classification sources of `WidthSixteenBinaryRankTailResidual`
with their per-source envelopes. This file repeats the declarations of `WidthSixteenBinaryRankTailResidual`
that build those sources, over the weighted source types. Every other declaration is
used from `WidthSixteenBinaryRankTailResidual`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding BinaryKernelRankTailResidual.Data BinaryKernelRankTailResidual.Data.cold BinaryKernelRankTailResidual.Data.cold_le BinaryKernelRankTailResidual.Data.cold_nonneg BinaryKernelRankTailResidual.Data.factorialPower BinaryKernelRankTailResidual.Data.finalSource BinaryKernelRankTailResidual.Data.hot BinaryKernelRankTailResidual.Data.hot_nonneg BinaryKernelRankTailResidual.Data.numericalMargin BinaryKernelRankTailResidual.Data.residualChoice BinaryKernelRankTailResidual.Data.source BinaryKernelRankTailResidual.Data.summed BinaryKernelRankTailResidual.Data.tail_gap BinaryKernelRankTailResidual.Data.theta BinaryKernelRankTailResidual.Data.width PreE7CompleteSourceNumericalData PreE7DegreeTwoPairQuotientSummedEnvelope PreE7DegreeTwoPairQuotientSummedEnvelope.R PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.eta PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.finiteR PreE7DegreeTwoPairQuotientSummedEnvelope.groupR PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.summed PreE7DegreeTwoPairQuotientSummedEnvelope.theta PreE7DegreeTwoPairSummedSource PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_le_D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.delta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.eta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.parameters PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.summed PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.theta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.NumericalMargin PreE7DegreeTwoPairSummedSource.NumericalMargin.D PreE7DegreeTwoPairSummedSource.NumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.NumericalMargin.combinedEta PreE7DegreeTwoPairSummedSource.NumericalMargin.combined_summed PreE7DegreeTwoPairSummedSource.NumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.NumericalMargin.delta PreE7DegreeTwoPairSummedSource.NumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.NumericalMargin.parameters PreE7DegreeTwoPairSummedSource.NumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.NumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.R PreE7DegreeTwoPairSummedSource.action PreE7DegreeTwoPairSummedSource.action_injective PreE7DegreeTwoPairSummedSource.coldCoefficient PreE7DegreeTwoPairSummedSource.eta PreE7DegreeTwoPairSummedSource.exceptionalRaw PreE7DegreeTwoPairSummedSource.exceptionalScalar PreE7DegreeTwoPairSummedSource.finiteR PreE7DegreeTwoPairSummedSource.groupR PreE7DegreeTwoPairSummedSource.mainCoefficient PreE7DegreeTwoPairSummedSource.summed PreE7DegreeTwoPairSummedSource.theta PreE7DegreeTwoPairSummedSource.toResidualChoice PreE7DegreeTwoPairSummedSource.toResidualChoiceAdditive PreE7DegreeTwoPairSummedSource.v PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleDirectCompleteSourceData PreE7SmallAdditiveData WidthSixteenBinaryRankTailResidual.Data WidthSixteenBinaryRankTailResidual.Data.cold WidthSixteenBinaryRankTailResidual.Data.cold_le WidthSixteenBinaryRankTailResidual.Data.cold_nonneg WidthSixteenBinaryRankTailResidual.Data.factorialPower WidthSixteenBinaryRankTailResidual.Data.finalSource WidthSixteenBinaryRankTailResidual.Data.hot WidthSixteenBinaryRankTailResidual.Data.hot_nonneg WidthSixteenBinaryRankTailResidual.Data.numericalMargin WidthSixteenBinaryRankTailResidual.Data.residualChoice WidthSixteenBinaryRankTailResidual.Data.source WidthSixteenBinaryRankTailResidual.Data.summed WidthSixteenBinaryRankTailResidual.Data.tail_gap WidthSixteenBinaryRankTailResidual.Data.theta WidthSixteenBinaryRankTailResidual.Data.width
namespace WidthSixteenBinaryRankTailResidual
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.WidthSixteenBinaryRankTailResidual hiding Data Data.cold Data.cold_le Data.cold_nonneg Data.factorialPower Data.finalSource Data.hot Data.hot_nonneg Data.numericalMargin Data.residualChoice Data.source Data.summed Data.tail_gap Data.theta Data.width
variable {w : ℕ} {U : PreE7NonPairActionClass w}
/-- The only mathematical input is the original complete-source sum. -/
structure Data (w : ℕ) (U : PreE7NonPairActionClass w) : Type where
  cold : ℝ
  theta : ℝ
  hot : ℝ
  factorialPower : ℕ
  cold_nonneg : 0 ≤ cold
  hot_nonneg : 0 ≤ hot
  cold_le : cold ≤ (2 : ℝ)^(1280 : ℕ)
  width : w=16
  tail_gap : theta ≤ (halfDegree w : ℝ)/4-preE7CharacterRho*w/4
  summed : ∀ (b : ℕ) (P : Subgroup (preE7NonPairAction w U × Equiv.Perm (Fin b)) → Prop),
    (∑ J : Subgroup (Equiv.Perm (Fin b)), fusionCompleteSourceSum (preE7NonPairAction w U) P J) ≤
      cold*(2 : ℝ)^(theta*b)*(subgroupCount b : ℝ)+
        BinaryKernelRankTailNumerics.raw hot factorialPower b
  weightedSummed : ∀ (b : ℕ)
      (P : Subgroup (preE7NonPairAction w U × Equiv.Perm (Fin b)) → Prop) (W : SourceWeight b),
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * fusionCompleteSourceSum (preE7NonPairAction w U) P J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J * (cold*(2 : ℝ)^(theta*b))) +
        W.bound * BinaryKernelRankTailNumerics.raw hot factorialPower b

namespace Data
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.WidthSixteenBinaryRankTailResidual.Data hiding cold cold_le cold_nonneg factorialPower finalSource hot hot_nonneg numericalMargin residualChoice source summed tail_gap theta width
variable (D : Data w U)

/-- The bound with the order weight `|J|^s`. -/
theorem orderSummed (s b : ℕ)
    (P : Subgroup (preE7NonPairAction w U × Equiv.Perm (Fin b)) → Prop) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        (Nat.card J : ℝ) ^ s * fusionCompleteSourceSum (preE7NonPairAction w U) P J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * (D.cold*(2 : ℝ)^(D.theta*b))) +
        (b.factorial : ℝ) ^ s * BinaryKernelRankTailNumerics.raw D.hot D.factorialPower b :=
  D.weightedSummed b P (orderSourceWeight s b)

def source : PreE7DegreeTwoPairSummedSource w U where
  R := Unit
  v := 1
  action := 1
  action_injective := fun _ _ _ => Subsingleton.elim _ _
  mainCoefficient := 0
  coldCoefficient := fun _ => D.cold
  eta := 0
  theta := D.theta
  mainCoefficient_nonneg := le_rfl
  coldCoefficient_nonneg := fun _ => D.cold_nonneg
  exceptionalRaw := BinaryKernelRankTailNumerics.raw D.hot D.factorialPower
  exceptionalRaw_nonneg := by
    intro b
    have hh := D.hot_nonneg
    unfold BinaryKernelRankTailNumerics.raw
    positivity
  summed := by
    intro b P
    simpa only [zero_mul,zero_add,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,Fintype.card_eq_nat_card,subgroupCount,mul_comm,mul_left_comm,mul_assoc]
      using! D.summed b P
  weightedSummed := by
    intro b P W
    simpa only [zero_mul,zero_add] using! D.weightedSummed b P W

private theorem parameters :
    PreE7CharacterEntryParameters preE7CharacterRho w 1 0
      (preE7CharacterRho*w/2) (1/8+preE7CharacterRho*w/4)
      (1/8+preE7CharacterRho*w/4) D.theta := by
  have ht := D.tail_gap
  have hw := D.width
  subst w
  constructor <;> norm_num [preE7CharacterRho,halfDegree] at * <;> assumption

/-- One constructor covers both width12 and16, with the original divisor. -/
def numericalMargin : D.source.AdditiveNumericalMargin where
  D := fun _ => (2 : ℝ)^(1280 : ℕ)
  T := fun _ => (2 : ℝ)^(1280 : ℕ)
  eta := 0
  theta := D.theta
  delta := preE7CharacterRho*w/2
  cutoff := 1/8+preE7CharacterRho*w/4
  alpha := 1/8+preE7CharacterRho*w/4
  alpha_eq := by ring
  D_nonneg := fun _ => by positivity
  T_nonneg := fun _ => by positivity
  T_le_D := fun _ => le_rfl
  width_upper := by have hw := D.width; omega
  parameters := D.parameters
  total_growth := by
    intro b
    have hw : 16 ≤ w := by have hw := D.width; omega
    calc
      _ = (2 : ℝ)^(1280 : ℝ) := by norm_num
      _ ≤ (2 : ℝ)^(100*(w : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : (16 : ℝ) ≤ w := by exact_mod_cast hw
        linarith
      _ ≤ _ := two_rpow_hundred_width_le_menuMass hw b
  summed := by
    intro b P
    apply (D.source.summed b P).trans
    refine add_le_add ?_ (le_refl _)
    apply Finset.sum_le_sum
    intro J _
    change 0*(2 : ℝ)^(0*(b : ℝ))*completeQuotientWeight (R := Unit) J+
      D.cold*(2 : ℝ)^(D.theta*b) ≤ _
    have hm : 0 ≤ ((2 : ℝ)^(1280 : ℕ)*(2 : ℝ)^(0*(b : ℝ)))*
        completeQuotientWeight (R := Unit) J := by
      exact mul_nonneg (by positivity) (completeQuotientWeight_nonneg J)
    have ht := mul_le_mul_of_nonneg_right D.cold_le
      (show 0 ≤ (2 : ℝ)^(D.theta*b) by positivity)
    simp only [zero_mul,Real.rpow_zero,mul_one] at hm
    simp only [zero_mul,zero_add,Real.rpow_zero,mul_one]
    exact ht.trans (le_add_of_nonneg_left hm)
  weightedSummed := by
    intro b P W
    apply (D.source.weightedSummed b P W).trans
    refine add_le_add ?_ (le_refl _)
    apply Finset.sum_le_sum
    intro J _
    apply mul_le_mul_of_nonneg_left _ (W.weight_nonneg J)
    change 0*(2 : ℝ)^(0*(b : ℝ))*completeQuotientWeight (R := Unit) J+
      D.cold*(2 : ℝ)^(D.theta*b) ≤ _
    have hm : 0 ≤ ((2 : ℝ)^(1280 : ℕ)*(2 : ℝ)^(0*(b : ℝ)))*
        completeQuotientWeight (R := Unit) J := by
      exact mul_nonneg (by positivity) (completeQuotientWeight_nonneg J)
    have ht := mul_le_mul_of_nonneg_right D.cold_le
      (show 0 ≤ (2 : ℝ)^(D.theta*b) by positivity)
    simp only [zero_mul,Real.rpow_zero,mul_one] at hm
    simp only [zero_mul,zero_add,Real.rpow_zero,mul_one]
    exact ht.trans (le_add_of_nonneg_left hm)
  rawExceptional := fun hc t =>
    _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.binaryRankTail_rawExceptional
      D.source (w/2) D.factorialPower D.hot (by have hw := D.width; omega) (by have hw := D.width; omega) D.hot_nonneg rfl hc t
  exceptional := by
    intro hc
    have ha : (1 : ℝ) ≤ Nat.card (Subgroup.normalizer
        (preE7NonPairAction w U : Set (Equiv.Perm (Fin w)))) := by
      exact_mod_cast (Nat.card_pos (α := Subgroup.normalizer
        (preE7NonPairAction w U : Set (Equiv.Perm (Fin w)))))
    have hh : 6 ≤ w/2 := by have hw := D.width; omega
    have hw : 2*(w/2)=w := by have hw := D.width; omega
    have heq : D.source.exceptionalScalar =
        BinaryKernelRankTailNumerics.pointed (w/2)
          (Nat.card (Subgroup.normalizer
            (preE7NonPairAction w U : Set (Equiv.Perm (Fin w)))) : ℝ)
          D.hot D.factorialPower := by
      funext b
      change growingQuotientNormalizedPointing b w _ *
          BinaryKernelRankTailNumerics.raw D.hot D.factorialPower b =
        growingQuotientNormalizedPointing b (2*(w/2)) _ *
          BinaryKernelRankTailNumerics.raw D.hot D.factorialPower b
      rw [hw]
    rw [heq]
    exact BinaryKernelRankTailNumerics.exponentialBound hc (w/2) D.factorialPower
      hh _ D.hot ha D.hot_nonneg

def residualChoice : PreE7NumericalRankTailResidualChoice w U :=
  D.source.toResidualChoiceAdditive D.numericalMargin

def finalSource : PreE7RankTailSourceOrYonedaTopData w U :=
  .inr (.inr D.residualChoice)

end Data
end WidthSixteenBinaryRankTailResidual
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu
