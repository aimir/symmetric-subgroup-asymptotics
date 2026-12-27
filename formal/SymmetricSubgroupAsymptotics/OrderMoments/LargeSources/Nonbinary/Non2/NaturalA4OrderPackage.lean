import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7Y1RankTailDecay
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Binary.BinaryRankTailOrderExceptional
import SymmetricSubgroupAsymptotics.OrderMoments.EarlierOrderPackage

/-!
# Weighted package of the natural width-four `A4` source

The natural `A4` action of width four bounds its complete sources one by one. A cold source,
one without a large index-three rank, has a regular `C3` quotient term and a cold term of slope
`1/3`. A hot source is bounded by the factorial power `(b!)^16` on each normal axis
(`completeSource_cold`, `completeSource_full`).

In the weighted sum the cold bounds are kept source by source and the hot sources are charged
with the bound of the weight (`weightedSummed`). The exceptional term is the rank tail with factorial power
`17 + s`, which decays at width four (`rankTail_orderExceptional_anyWidth`). These give the
weighted package (`orderPackage`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu

open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu

namespace PreE7NaturalA4Source

attribute [-instance] SymmetricSubgroupAsymptotics.originalNormalFintype

variable {w : ℕ} {i : PreE7NonPairActionClass w}
  (S : PreE7NaturalA4Source w i)

include S in
theorem axis_cold {b : ℕ}
    (P : Subgroup (preE7NonPairAction w i × Equiv.Perm (Fin b)) → Prop)
    (N : {N : Subgroup (preE7NonPairAction w i) // N.Normal})
    (J : Subgroup (Equiv.Perm (Fin b)))
    (hJ : ¬ IndexThreeRankHot (51 / 200) J) :
    fusionSurvivingEpiCount (preE7NonPairAction w i) P N J ≤
      completeQuotientWeight (R := CyclicThree) J +
        156 * (2 : ℝ) ^ ((1 / 3 : ℝ) * b) := by
  have hw := S.degree
  subst w
  let actionEquiv : preE7NonPairAction 4 i ≃* NaturalA4RankTail.A4 :=
    MulEquiv.subgroupCongr S.alternating
  refine (fusionSurvivingEpiCount_le_groupEpimorphism_card _ _ N J).trans ?_
  haveI : N.1.Normal := N.2
  by_cases hN : N.1 = ⊥
  · let e : (preE7NonPairAction 4 i ⧸ N.1) ≃* NaturalA4RankTail.A4 :=
      (QuotientGroup.quotientMulEquivOfEq hN).trans
        ((QuotientGroup.quotientBot).trans actionEquiv)
    rw [fusionGroupEpimorphism_card_congr (MulEquiv.refl J) e]
    exact (NaturalA4RankTail.bottom_epi_cold J hJ).trans
      (le_add_of_nonneg_left (completeQuotientWeight_nonneg J))
  · let N' : Subgroup NaturalA4RankTail.A4 :=
      N.1.map actionEquiv.toMonoidHom
    haveI hN'normal : N'.Normal := N.2.map _ actionEquiv.surjective
    have hN' : N' ≠ ⊥ := by
      intro hb
      apply hN
      rw [eq_bot_iff]
      intro x hx
      have hx' : actionEquiv x ∈ N' := ⟨x, hx, rfl⟩
      rw [hb] at hx'
      exact (Subgroup.mem_bot).mpr
        (actionEquiv.injective ((Subgroup.mem_bot.mp hx').trans (map_one _).symm))
    let e : (preE7NonPairAction 4 i ⧸ N.1) ≃*
        (NaturalA4RankTail.A4 ⧸ N') :=
      QuotientGroup.congr N.1 N' actionEquiv rfl
    rw [fusionGroupEpimorphism_card_congr (MulEquiv.refl J) e]
    exact (NaturalA4RankTail.nonbottom_epi_le_weight
      ⟨N', hN'normal⟩ hN' J).trans (le_add_of_nonneg_right (by positivity))

include S in
theorem completeSource_cold {b : ℕ}
    (P : Subgroup (preE7NonPairAction w i × Equiv.Perm (Fin b)) → Prop)
    (J : Subgroup (Equiv.Perm (Fin b)))
    (hJ : ¬ IndexThreeRankHot (51 / 200) J) :
    fusionCompleteSourceSum (preE7NonPairAction w i) P J ≤
      (PreE7B6ActionCertificate.normalCount (preE7NonPairAction w i) : ℝ) *
        completeQuotientWeight (R := CyclicThree) J +
      (156 * (PreE7B6ActionCertificate.normalCount
        (preE7NonPairAction w i) : ℝ)) *
          (2 : ℝ) ^ ((1 / 3 : ℝ) * b) := by
  unfold fusionCompleteSourceSum PreE7B6ActionCertificate.normalCount
  refine (Finset.sum_le_sum (fun N _ => axis_cold S P N J hJ)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card] <;> ring

include S in
theorem completeSource_full {b : ℕ}
    (P : Subgroup (preE7NonPairAction w i × Equiv.Perm (Fin b)) → Prop)
    (J : Subgroup (Equiv.Perm (Fin b))) :
    fusionCompleteSourceSum (preE7NonPairAction w i) P J ≤
      (PreE7B6ActionCertificate.normalCount (preE7NonPairAction w i) : ℝ) *
        ((Nat.factorial b : ℕ) : ℝ) ^ 16 := by
  have hw := S.degree
  subst w
  unfold fusionCompleteSourceSum PreE7B6ActionCertificate.normalCount
  refine (Finset.sum_le_sum (g := fun _ => ((Nat.factorial b : ℕ) : ℝ) ^ 16)
    (fun N _ => ?_)).trans (le_of_eq ?_)
  · refine (fusionSurvivingEpiCount_le_groupEpimorphism_card _ _ N J).trans ?_
    have hU : Nat.card (preE7NonPairAction 4 i) ≤ 2 ^ 16 := by
      have h := Nat.card_le_card_of_injective
        (Subtype.val : preE7NonPairAction 4 i → Equiv.Perm (Fin 4))
        Subtype.val_injective
      rw [Nat.card_perm, Nat.card_fin] at h
      exact h.trans (by norm_num)
    have hQ : Nat.card (preE7NonPairAction 4 i ⧸ N.1) ≤ 2 ^ 16 :=
      (Nat.card_le_card_of_surjective _
        (QuotientGroup.mk_surjective (s := N.1))).trans hU
    exact_mod_cast groupEpimorphism_card_le_factorial_pow J hQ
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]

/-- The exceptional term of the natural `A4` source. -/
def exceptionalTerm (b : ℕ) : ℝ :=
  (PreE7B6ActionCertificate.normalCount (preE7NonPairAction w i) : ℝ) *
    ((Nat.factorial b : ℕ) : ℝ) ^ 16 *
      ((Nat.factorial b : ℝ) *
        ((2 : ℝ) ^ (-((rankTail51Tilt b : ℝ) * (51 / 200) * b)) *
          (subgroupCount (b + 2 * rankTail51Tilt b) : ℝ)))

theorem exceptionalTerm_eq (b : ℕ) :
    exceptionalTerm (w := w) (i := i) b =
      BinaryKernelRankTailNumerics.raw
        (PreE7B6ActionCertificate.normalCount (preE7NonPairAction w i) : ℝ) 17 b := by
  unfold exceptionalTerm BinaryKernelRankTailNumerics.raw
  ring

include S in
/-- The source-summed envelope of the natural `A4` source, for every source weight. -/
theorem weightedSummed (b : ℕ)
    (P : Subgroup (preE7NonPairAction w i × Equiv.Perm (Fin b)) → Prop) (W : SourceWeight b) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * fusionCompleteSourceSum (preE7NonPairAction w i) P J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
        (((PreE7B6ActionCertificate.normalCount (preE7NonPairAction w i) : ℝ) *
            (2 : ℝ) ^ ((0 : ℝ) * b)) * completeQuotientWeight (R := CyclicThree) J +
          (156 * (PreE7B6ActionCertificate.normalCount (preE7NonPairAction w i) : ℝ)) *
            (2 : ℝ) ^ ((1 / 3 : ℝ) * b))) +
        W.bound * exceptionalTerm (w := w) (i := i) b := by
  have hD : (0 : ℝ) ≤ PreE7B6ActionCertificate.normalCount (preE7NonPairAction w i) :=
    Nat.cast_nonneg _
  have h := _root_.SymmetricSubgroupAsymptotics.OrderMoments.SourceWeight.sum_mul_le_of_hot_cold W
    (fun J => fusionCompleteSourceSum (preE7NonPairAction w i) P J)
    (fun J => (PreE7B6ActionCertificate.normalCount (preE7NonPairAction w i) : ℝ) *
        completeQuotientWeight (R := CyclicThree) J +
      (156 * (PreE7B6ActionCertificate.normalCount (preE7NonPairAction w i) : ℝ)) *
        (2 : ℝ) ^ ((1 / 3 : ℝ) * b))
    (fun J => IndexThreeRankHot (51 / 200) J) (exceptionalTerm (w := w) (i := i) b)
    (fun J => fusionCompleteSourceSum_nonneg _ _ J)
    (fun J => add_nonneg (mul_nonneg hD (completeQuotientWeight_nonneg J))
      (mul_nonneg (by positivity) (by positivity)))
    (fun J hJ => completeSource_cold S P J hJ) ?_
  · simpa only [zero_mul, Real.rpow_zero, mul_one] using! h
  · refine (Finset.sum_le_sum (fun J _ => completeSource_full S P J)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (le_of_eq (mul_comm _ _)).trans ?_
    unfold exceptionalTerm
    exact mul_le_mul_of_nonneg_left
      ((indexThreeRankHot_card_le (51 / 200) b).trans
        (mul_le_mul_of_nonneg_left (binaryRankHot51_card_le b) (Nat.cast_nonneg _)))
      (mul_nonneg hD (by positivity))

/-- The comparator degree of the natural `A4` certificate. -/
theorem comparatorDegree_eq : paddedComparatorDegree preE7CharacterRho 3 4 = 3 := by
  norm_num [paddedComparatorDegree, preE7CharacterRho, evenWidth, halfDegree]
  exact Nat.floor_le_of_le (by norm_num)

include S in
/-- The weighted package of the natural `A4` source. -/
def orderPackage : PreE7EarlierOrderPackage .saprim w i := by
  have hw := S.degree
  subst hw
  exact PreE7EarlierOrderPackage.ofSummedBase S.numericalPackage
    comparatorDegree_eq.symm NaturalA4RankTail.comparatorAction
    NaturalA4RankTail.comparatorAction_injective
    (fun b => exceptionalTerm (w := 4) (i := i) b) (fun b => by
      rw [exceptionalTerm_eq]
      unfold BinaryKernelRankTailNumerics.raw
      positivity)
    (fun b P _ W => weightedSummed S b P W)
    (fun hc t => by
      have h := rankTail_rawExceptional_anyWidth (preE7NonPairAction 4 i) 2 17
        (PreE7B6ActionCertificate.normalCount (preE7NonPairAction 4 i) : ℝ) rfl
        (Nat.cast_nonneg _) hc t
      simpa only [exceptionalTerm_eq] using h)
    (by norm_num)

end PreE7NaturalA4Source

end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu

end
