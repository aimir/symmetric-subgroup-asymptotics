import SymmetricSubgroupAsymptotics.Binary.Pair.BinaryPairCompleteMomentLift
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Binary.BinaryElementaryCompleteMomentLift

/-!
# Weighted complete moments through an actual binary pair kernel

The weighted forms of `BinaryPairCompleteMomentLift.axis_sum_le` and
`BinaryPairCompleteMomentLift.complete_moment_le`. A cold source keeps its bound, times the
source weight, such as `|J|^s`. The hot sources are counted together, and their weight is at most
the bound of the weight, `(b!)^s` for `|J|^s`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators

namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.BinaryPairCompleteMomentLift
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.OriginalKernelModuleChart
open _root_.SymmetricSubgroupAsymptotics.OrderMoments
open _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.BinaryElementaryCompleteMomentLift

private theorem coefficient_le {Q R : Type} [Group Q] [Finite Q] [Group R] [Finite R]
    (m t : ℕ) (hQ : Nat.card Q ≤ 2^m) (hR : Nat.card R ≤ 2^t) :
    ((Nat.card Q^Nat.log 2 (Nat.card R) : ℕ) : ℝ) ≤ (2 : ℝ)^(m*t) := by
  have ht : Nat.log 2 (Nat.card R) ≤ t := by
    have hh : Nat.card R < 2^(t+1) := hR.trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
    have hl := Nat.log_lt_of_lt_pow (Nat.card_pos (α := R)).ne' hh
    omega
  have hp : Nat.card Q^Nat.log 2 (Nat.card R) ≤ 2^(m*t) := calc
    _ ≤ (2^m)^Nat.log 2 (Nat.card R) := Nat.pow_le_pow_left hQ _
    _ ≤ (2^m)^t := Nat.pow_le_pow_right (by positivity) ht
    _ = _ := by rw [←pow_mul]
  exact_mod_cast hp

variable {X : Type} [Finite X] {U : Subgroup (Equiv.Perm X)} {n : ℕ}
    (F : BinaryPairFrame U (Fin n))

/-- The weighted form of `BinaryPairCompleteMomentLift.axis_sum_le`. -/
theorem axis_orderSum_le {c : ℕ}
    (hu : UniformSubrepresentationGeneratorBound
      (permutationFunctionRepresentation (ZMod 2) F.top.range (Fin n)) c)
    (m t : ℕ) (hU : Nat.card U ≤ 2^m) (hT : Nat.card F.top.range ≤ 2^t)
    (N : Subgroup U) [N.Normal] (b : ℕ) (W : SourceWeight b) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * (Nat.card (GroupEpimorphism J (U ⧸ N)) : ℝ)) ≤
      W.bound * BinaryKernelRankTailNumerics.raw 1 (m+2^t) b +
        ((2 : ℝ)^(m*t)*(2 : ℝ)^(((51/200 : ℝ)*c)*b))*
          ∑ J : Subgroup (Equiv.Perm (Fin b)),
            W.weight J * completeQuotientWeight (R := F.top.range) J := by
  let pi := F.top.rangeRestrict
  let A := F.actualKernelModule
  let E := F.actualOriginalKernelChart
  let f := sectionTop pi N F.top.rangeRestrict_surjective
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (pi.ker ⊔ N) q
    exact ⟨pi g,sectionTop_apply pi N F.top.rangeRestrict_surjective g⟩
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  have hq : Nat.card (U ⧸ N) ≤ 2^m :=
    (Nat.card_le_card_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)).trans hU
  have hr : Nat.card (U ⧸ (pi.ker ⊔ N)) ≤ 2^t :=
    (Nat.card_le_card_of_surjective f hf).trans hT
  let K : ℝ := (2 : ℝ)^(m*t)*(2 : ℝ)^(((51/200 : ℝ)*c)*b)
  have hc (J : Subgroup (Equiv.Perm (Fin b)))
      (hJ : ¬FiniteTopKernelRankHot (U ⧸ (pi.ker ⊔ N)) (51/200) J) :
      (Nat.card (GroupEpimorphism J (U ⧸ N)) : ℝ) ≤
        K*completeQuotientWeight (R := F.top.range) J := by
    have hh := FiniteTopBinaryDualKernelGeneratorColdCount.cold_card_le
      (base pi N) (base_surjective pi N) (E.sectionRepresentation pi A N)
      (E.quotientChart pi A N)
      (F.actualSectionDualGeneratedBy (permutationFunctionRepresentation_dual_uniform hu) N) b J hJ
    have hepi : (Nat.card (GroupEpimorphism J (U ⧸ (pi.ker ⊔ N))) : ℝ) ≤
        completeQuotientWeight (R := F.top.range) J :=
      card_groupEpimorphism_le_completeQuotientWeight J ⟨f.ker,inferInstance⟩ e.symm
    have hcoeff := coefficient_le m t hq hr
    exact hh.trans (by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul hepi hcoeff (by positivity) (completeQuotientWeight_nonneg J))
        (show 0 ≤ (2 : ℝ)^(((51/200 : ℝ)*c)*b) by positivity)
      apply hmul.trans_eq
      dsimp [K]
      ring)
  have hh := variable_cold_orderSum_le (T := U ⧸ (pi.ker ⊔ N)) m hq b W
    (fun J => K*completeQuotientWeight (R := F.top.range) J)
    (fun J => mul_nonneg (by dsimp [K]; positivity) (completeQuotientWeight_nonneg J)) hc
  have hmul : (∑ J : Subgroup (Equiv.Perm (Fin b)),
      W.weight J * (K * completeQuotientWeight (R := F.top.range) J)) =
      K * ∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * completeQuotientWeight (R := F.top.range) J := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ => by ring
  rw [hmul, add_comm] at hh
  exact hh.trans (add_le_add_left (raw_le_of_card_le W.bound W.bound_nonneg b m _ t hr) _)

/-- The weighted form of `BinaryPairCompleteMomentLift.complete_moment_le`. -/
theorem complete_orderMoment_le {c : ℕ}
    (hu : UniformSubrepresentationGeneratorBound
      (permutationFunctionRepresentation (ZMod 2) F.top.range (Fin n)) c)
    (m t : ℕ) (hU : Nat.card U ≤ 2^m) (hT : Nat.card F.top.range ≤ 2^t) (b : ℕ) (W : SourceWeight b) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * completeQuotientWeight (R := U) J) ≤
      (Nat.card {N : Subgroup U // N.Normal} : ℝ)*
        (W.bound * BinaryKernelRankTailNumerics.raw 1 (m+2^t) b +
          ((2 : ℝ)^(m*t)*(2 : ℝ)^(((51/200 : ℝ)*c)*b))*
            ∑ J : Subgroup (Equiv.Perm (Fin b)),
              W.weight J * completeQuotientWeight (R := F.top.range) J) := by
  have hswap :
      (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * completeQuotientWeight (R := U) J) =
      ∑ N : {N : Subgroup U // N.Normal},
        ∑ J : Subgroup (Equiv.Perm (Fin b)),
          W.weight J * (Nat.card (GroupEpimorphism J (U ⧸ N.val)) : ℝ) := by
    unfold completeQuotientWeight completeQuotientCount
    simp only [Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr (by ext N; simp)
    intro N _
    apply Finset.sum_congr (by ext J; simp)
    intro J _
    rfl
  rw [hswap]
  calc
    _ ≤ ∑ N : {N : Subgroup U // N.Normal},
        (W.bound * BinaryKernelRankTailNumerics.raw 1 (m+2^t) b +
          ((2 : ℝ)^(m*t)*(2 : ℝ)^(((51/200 : ℝ)*c)*b))*
            ∑ J : Subgroup (Equiv.Perm (Fin b)),
              W.weight J * completeQuotientWeight (R := F.top.range) J) := by
      apply Finset.sum_le_sum
      intro N _
      letI : N.val.Normal := N.property
      exact axis_orderSum_le F hu m t hU hT N.val b W
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_eq_nat_card]

end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.BinaryPairCompleteMomentLift
