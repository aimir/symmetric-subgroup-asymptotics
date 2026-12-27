import SymmetricSubgroupAsymptotics.Binary.BinaryElementaryCompleteMomentLift
import SymmetricSubgroupAsymptotics.OrderMoments.SummedExceptionalOrderEngine

/-!
# Weighted complete moments through an actual elementary binary kernel

The weighted forms of `BinaryElementaryCompleteMomentLift.axis_sum_le` and
`BinaryElementaryCompleteMomentLift.complete_moment_le`. A cold source keeps its bound, times the
source weight, such as `|J|^s`. The hot sources are counted together, and their weight is at most
the bound of the weight, `(b!)^s` for `|J|^s`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators

namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.BinaryElementaryCompleteMomentLift
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.OriginalKernelModuleChart
open _root_.SymmetricSubgroupAsymptotics.OrderMoments

/-- The weighted form of the cold/hot split of the epimorphism sum. -/
theorem variable_cold_orderSum_le
    {Q T : Type} [Group Q] [Finite Q] [Group T] [Finite T]
    (m : ℕ) (hQ : Nat.card Q ≤ 2^m) (b : ℕ) (W : SourceWeight b)
    (cold : Subgroup (Equiv.Perm (Fin b)) → ℝ) (hcold : ∀ J, 0 ≤ cold J)
    (hbound : ∀ J, ¬FiniteTopKernelRankHot T (51/200) J →
      (Nat.card (GroupEpimorphism J Q) : ℝ) ≤ cold J) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * (Nat.card (GroupEpimorphism J Q) : ℝ)) ≤
      ∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J * cold J +
        W.bound * BinaryKernelRankTailNumerics.raw 1 (m+Nat.card T) b := by
  have hh := finiteTopKernelRankHot51_epi_sum_le T Q m hQ b
  exact W.sum_mul_le_of_hot_cold _ cold (FiniteTopKernelRankHot T (51/200)) _
    (fun _ => by positivity) hcold hbound
    (by simpa only [BinaryKernelRankTailNumerics.raw, one_mul] using! hh)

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

/-- The hot rank tail grows with the order of the residual top. -/
theorem raw_le_of_card_le (M : ℝ) (hM : 0 ≤ M) (b m k t : ℕ) (hk : k ≤ 2^t) :
    M * BinaryKernelRankTailNumerics.raw 1 (m+k) b ≤
      M * BinaryKernelRankTailNumerics.raw 1 (m+2^t) b := by
  apply mul_le_mul_of_nonneg_left _ hM
  unfold BinaryKernelRankTailNumerics.raw
  simp only [one_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_right₀
    (by exact_mod_cast Nat.succ_le_iff.mpr (Nat.factorial_pos b)) (Nat.add_le_add_left hk m)

variable {U B : Type} [Group U] [Finite U] [Group B] [Finite B]
    (pi : U →* B) (hpi : Function.Surjective pi)
    (A : Rep.{0} (ZMod 2) B)
    (E : OriginalKernelModuleChart pi A)

include pi hpi E in
/-- The weighted form of `BinaryElementaryCompleteMomentLift.axis_sum_le`. -/
theorem axis_orderSum_le {c : ℕ}
    (hu : UniformSubrepresentationGeneratorBound A.ρ.dual c)
    (m t : ℕ) (hU : Nat.card U ≤ 2^m) (hT : Nat.card B ≤ 2^t)
    (N : Subgroup U) [N.Normal] (b : ℕ) (W : SourceWeight b) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * (Nat.card (GroupEpimorphism J (U ⧸ N)) : ℝ)) ≤
      W.bound * BinaryKernelRankTailNumerics.raw 1 (m+2^t) b +
        ((2 : ℝ)^(m*t)*(2 : ℝ)^(((51/200 : ℝ)*c)*b))*
          ∑ J : Subgroup (Equiv.Perm (Fin b)),
            W.weight J * completeQuotientWeight (R := B) J := by
  let f := sectionTop pi N hpi
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (pi.ker ⊔ N) q
    exact ⟨pi g,sectionTop_apply pi N hpi g⟩
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  have hq : Nat.card (U ⧸ N) ≤ 2^m :=
    (Nat.card_le_card_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)).trans hU
  have hr : Nat.card (U ⧸ (pi.ker ⊔ N)) ≤ 2^t :=
    (Nat.card_le_card_of_surjective f hf).trans hT
  let K : ℝ := (2 : ℝ)^(m*t)*(2 : ℝ)^(((51/200 : ℝ)*c)*b)
  have hc (J : Subgroup (Equiv.Perm (Fin b)))
      (hJ : ¬FiniteTopKernelRankHot (U ⧸ (pi.ker ⊔ N)) (51/200) J) :
      (Nat.card (GroupEpimorphism J (U ⧸ N)) : ℝ) ≤
        K*completeQuotientWeight (R := B) J := by
    have hh := FiniteTopBinaryDualKernelGeneratorColdCount.cold_card_le
      (base pi N) (base_surjective pi N) (E.sectionRepresentation pi A N)
      (E.quotientChart pi A N)
      (E.sectionDualGeneratedBy_of_uniform pi A hpi hu N) b J hJ
    have hepi : (Nat.card (GroupEpimorphism J (U ⧸ (pi.ker ⊔ N))) : ℝ) ≤
        completeQuotientWeight (R := B) J :=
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
    (fun J => K*completeQuotientWeight (R := B) J)
    (fun J => mul_nonneg (by dsimp [K]; positivity) (completeQuotientWeight_nonneg J)) hc
  have hmul : (∑ J : Subgroup (Equiv.Perm (Fin b)),
      W.weight J * (K * completeQuotientWeight (R := B) J)) =
      K * ∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * completeQuotientWeight (R := B) J := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ => by ring
  rw [hmul, add_comm] at hh
  exact hh.trans (add_le_add_left (raw_le_of_card_le W.bound W.bound_nonneg b m _ t hr) _)

include pi hpi E in
/-- The weighted form of `BinaryElementaryCompleteMomentLift.complete_moment_le`. -/
theorem complete_orderMoment_le {c : ℕ}
    (hu : UniformSubrepresentationGeneratorBound A.ρ.dual c)
    (m t : ℕ) (hU : Nat.card U ≤ 2^m) (hT : Nat.card B ≤ 2^t) (b : ℕ) (W : SourceWeight b) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * completeQuotientWeight (R := U) J) ≤
      (Nat.card {N : Subgroup U // N.Normal} : ℝ)*
        (W.bound * BinaryKernelRankTailNumerics.raw 1 (m+2^t) b +
          ((2 : ℝ)^(m*t)*(2 : ℝ)^(((51/200 : ℝ)*c)*b))*
            ∑ J : Subgroup (Equiv.Perm (Fin b)),
              W.weight J * completeQuotientWeight (R := B) J) := by
  letI : Fintype U := Fintype.ofFinite U
  have hswap :
      (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * completeQuotientWeight (R := U) J) =
      ∑ N : {N : Subgroup U // N.Normal},
        ∑ J : Subgroup (Equiv.Perm (Fin b)),
          W.weight J * (Nat.card (GroupEpimorphism J (U ⧸ N.val)) : ℝ) := by
    unfold completeQuotientWeight completeQuotientCount
    simp only [Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    try congr!
  rw [hswap]
  calc
    _ ≤ ∑ N : {N : Subgroup U // N.Normal},
        (W.bound * BinaryKernelRankTailNumerics.raw 1 (m+2^t) b +
          ((2 : ℝ)^(m*t)*(2 : ℝ)^(((51/200 : ℝ)*c)*b))*
            ∑ J : Subgroup (Equiv.Perm (Fin b)),
              W.weight J * completeQuotientWeight (R := B) J) := by
      apply Finset.sum_le_sum
      intro N _
      letI : N.val.Normal := N.property
      exact axis_orderSum_le pi hpi A E hu m t hU hT N.val b W
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_eq_nat_card]

end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.BinaryElementaryCompleteMomentLift
