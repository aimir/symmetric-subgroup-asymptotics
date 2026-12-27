module

public import SymmetricSubgroupAsymptotics.OrderMoments.EvenCriticalOrderSum
public import SymmetricSubgroupAsymptotics.Counting.OddProfileAssembly
public import SymmetricSubgroupAsymptotics.GroupTheory.OddCriticalProfiles
public import SymmetricSubgroupAsymptotics.Markers.OddCriticalLiteral

@[expose] public section

/-!
# The odd critical subgroups weighted by their order

The odd critical subgroups of `S_{2R+1}` have either a fixed point or an `S_3` marker. A model
with a fixed point is a critical model of rank `R` of the same order. A model with an `S_3`
marker contracts to a critical model of rank `R` with one more `C_2` block, and the contraction
divides the order by `3`. So the `S_3` sector carries the factor `3^s / 6`, as in the weighted
benchmark, and the critical order moment at `2R+1` is the weighted benchmark up to a factor
`1 + O(2^{-3R/16})` (`oddCriticalOrderMoment_relative_error`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-! ### Assembly -/

/-- The critical order moment at an odd degree is the sum over the odd critical family. -/
theorem criticalOrderMoment_odd (s R : ℕ) :
    criticalOrderMoment s (2 * R + 1) =
      ∑ᶠ J : OddCriticalSubgroups R, (Nat.card J.1 : ℝ) ^ s :=
  finsum_subtype_eq_of_iff Subtype.val Subtype.val_injective (isCriticalSubgroup_odd_iff R)
    (fun H => (Nat.card H : ℝ) ^ s)

/-- An isomorphism invariant summed over the odd critical family, by marker and profile. -/
theorem oddCritical_invariantSum_indexed (R : ℕ) {f : ∀ (G : Type) [Group G], ℝ}
    (hf : IsGroupInvariant f) :
    ∑ᶠ H : OddCriticalSubgroups R, f H.1 =
      ((2 * R + 1).factorial : ℝ) * ∑ p : OddCriticalProfileIndex R,
        ((oddCriticalIndexPair R p).2.weight : ℝ) /
          (if (oddCriticalIndexPair R p).1 then 6 else 1) *
          ∑ᶠ K : OddCriticalModelSubgroups (oddCriticalIndexPair R p).1
            (oddCriticalIndexPair R p).2, f K.1 := by
  rw [assembledOrbitProfilesOn_fin_invariantSum
    (m := oddCriticalIndexMultiplicity R)
    (P := fun p ↦ OrbitProfileFull (m := oddCriticalIndexMultiplicity R p)
      oddCriticalActionSubgroup 1)
    (2 * R + 1) (oddCriticalIndex_degree R) (oddCriticalIndexMultiplicity_injective R)
    (fun _ _ h ↦ h)
    (fun p ↦ orbitProfileFull_family_natural (oddCriticalIndexMultiplicity R p)
      oddCriticalActionSubgroup)
    oddCriticalAction_transitive oddCriticalAction_types_separated hf, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hw : (∏ i, (Nat.card (Subgroup.normalizer (oddCriticalActionSubgroup i :
      Set (Equiv.Perm (oddCriticalActionPoints i)))) : ℝ) ^ oddCriticalIndexMultiplicity R p i *
        (oddCriticalIndexMultiplicity R p i).factorial)⁻¹ =
      ((oddCriticalIndexPair R p).2.weight : ℝ) /
        (if (oddCriticalIndexPair R p).1 then 6 else 1) := by
    have h := congrArg (fun x : ℚ ↦ (x : ℝ))
      (oddCriticalMultiplicity_weight (oddCriticalIndexPair R p).1 (oddCriticalIndexPair R p).2)
    simp only [Rat.cast_inv, Rat.cast_prod, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
      Rat.cast_div, apply_ite (fun x : ℚ ↦ (x : ℝ)), Rat.cast_ofNat, Rat.cast_one] at h
    exact h
  have hsum : (∑ᶠ K : OddCriticalModelSubgroups (oddCriticalIndexPair R p).1
      (oddCriticalIndexPair R p).2, f K.1) =
      ∑ᶠ K : {K // OrbitProfileFull (m := oddCriticalIndexMultiplicity R p)
        oddCriticalActionSubgroup 1 K}, f K.1 := rfl
  rw [hsum, div_eq_mul_inv, hw]
  ring

/-- An isomorphism invariant summed over the odd critical family, by marker. -/
theorem oddCritical_invariantSum (R : ℕ) (hR : 0 < R) {f : ∀ (G : Type) [Group G], ℝ}
    (hf : IsGroupInvariant f) :
    ∑ᶠ H : OddCriticalSubgroups R, f H.1 =
      ((2 * R + 1).factorial : ℝ) *
        ((∑ p : criticalProfiles R, (p.1.weight : ℝ) *
            ∑ᶠ K : OddCriticalModelSubgroups false p.1, f K.1) +
          (∑ p : criticalProfiles (R - 1), (p.1.weight : ℝ) *
            ∑ᶠ K : OddCriticalModelSubgroups true p.1, f K.1) / 6) := by
  rw [oddCritical_invariantSum_indexed R hf]
  congr 1
  rw [Fintype.sum_sum_type]
  simp only [oddCriticalIndexPair, Bool.false_eq_true, ↓reduceIte, div_one]
  congr 1
  let e : {p : criticalProfiles (R - 1) // 0 < R} ≃ criticalProfiles (R - 1) :=
    { toFun := Subtype.val
      invFun := fun p ↦ ⟨p, hR⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  rw [Finset.sum_div]
  have hsum := e.sum_comp (fun p : criticalProfiles (R - 1) ↦
    (p.1.weight : ℝ) * (∑ᶠ K : OddCriticalModelSubgroups true p.1, f K.1) / 6)
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro p _
  dsimp [e]
  ring

/-- The odd critical subgroups weighted by `|H|^s`, by marker. -/
theorem oddCritical_orderSum (s R : ℕ) (hR : 0 < R) :
    ∑ᶠ H : OddCriticalSubgroups R, (Nat.card H.1 : ℝ) ^ s =
      ((2 * R + 1).factorial : ℝ) *
        ((∑ p : criticalProfiles R, (p.1.weight : ℝ) *
            ∑ᶠ K : OddCriticalModelSubgroups false p.1, (Nat.card K.1 : ℝ) ^ s) +
          (∑ p : criticalProfiles (R - 1), (p.1.weight : ℝ) *
            ∑ᶠ K : OddCriticalModelSubgroups true p.1, (Nat.card K.1 : ℝ) ^ s) / 6) :=
  oddCritical_invariantSum R hR (orderWeight_isGroupInvariant s)

/-! ### The two marker sectors -/

/-- A model with a fixed point has the order of its critical model. -/
theorem oddSingletonModelEquiv_card (p : CriticalProfile)
    (K : OddCriticalModelSubgroups false p) :
    Nat.card (oddSingletonModelEquiv p K).1 = Nat.card K.1 := by
  change Nat.card (((K.1.comap (orbitProfileProductAction (oddCriticalMultiplicity false p)
    oddCriticalActionSubgroup)).map (oddSingletonProductEquiv p).toMonoidHom).map
      (orbitProfileProductAction p.multiplicity criticalActionSubgroup)) = _
  rw [Subgroup.card_map_of_injective
      (orbitProfileProductAction_injective p.multiplicity criticalActionSubgroup),
    Subgroup.card_map_of_injective (oddSingletonProductEquiv p).injective]
  have hK := orbitProfileFull_le_product_range K.2
  conv_rhs => rw [← Subgroup.map_comap_eq_self hK]
  rw [Subgroup.card_map_of_injective
    (orbitProfileProductAction_injective (oddCriticalMultiplicity false p)
      oddCriticalActionSubgroup)]

section Contraction

variable {D : Type*} [Group D] [Finite D]

/-- The marker contraction has kernel `A_3`. -/
theorem oddMarkerContraction_ker_card :
    Nat.card (oddMarkerContraction (D := D)).ker = 3 := by
  have h := Subgroup.card_ker_mul_card_of_surjective
    (oddMarkerContraction_surjective (D := D))
  rw [Nat.card_prod, Nat.card_prod, oddMarker_group_card] at h
  have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card]
    rfl
  rw [h2] at h
  have hD : 0 < Nat.card D := Nat.card_pos
  have : Nat.card (oddMarkerContraction (D := D)).ker * 2 = 6 := by
    apply Nat.eq_of_mul_eq_mul_right hD
    linarith
  omega

/-- The contraction of a subgroup with full marker projection divides its order by `3`. -/
theorem oddMarkerContraction_map_card (hfour : ∀ d : D, d ^ 4 = 1)
    (H : Subgroup (OddMarkerGroup × D))
    (hfull : H.map (MonoidHom.fst OddMarkerGroup D) = ⊤) :
    Nat.card H = 3 * Nat.card (H.map (oddMarkerContraction (D := D))) := by
  have hker := oddMarker_forced_kernel hfour H hfull
  have h := card_comap_of_surjective (oddMarkerContraction_surjective (D := D))
    (H.map oddMarkerContraction)
  rw [Subgroup.comap_map_eq_self hker, oddMarkerContraction_ker_card] at h
  exact h

end Contraction

/-- A model with an `S_3` marker has three times the order of its contracted critical model. -/
theorem oddS3ModelEquiv_card (p : CriticalProfile) (K : OddCriticalModelSubgroups true p) :
    Nat.card K.1 = 3 * Nat.card (oddS3ModelEquiv p K).1 := by
  set H := OddCriticalProfiles.oddFullSubgroupEquiv (oddS3OriginalProductEquiv p)
    (OrbitProfileProductFull (oddCriticalMultiplicity true p) oddCriticalActionSubgroup)
    (MarkerProductFull p) (oddS3OriginalProduct_full_iff p)
    ((orbitProfileProductFullEquiv (oddCriticalMultiplicity true p)
      oddCriticalActionSubgroup).symm K) with hH
  have hHval : H.1 = (K.1.comap (orbitProfileProductAction (oddCriticalMultiplicity true p)
      oddCriticalActionSubgroup)).map (oddS3OriginalProductEquiv p).toMonoidHom := rfl
  have hK : Nat.card K.1 = Nat.card H.1 := by
    rw [hHval, Subgroup.card_map_of_injective (oddS3OriginalProductEquiv p).injective]
    have hle := orbitProfileFull_le_product_range K.2
    conv_lhs => rw [← Subgroup.map_comap_eq_self hle]
    rw [Subgroup.card_map_of_injective
      (orbitProfileProductAction_injective (oddCriticalMultiplicity true p)
        oddCriticalActionSubgroup)]
  have himage : (oddS3ModelEquiv p K).1 =
      ((H.1.map (oddMarkerContraction (D := CriticalOriginalProduct p))).map
        (criticalAddC2ProductEquiv p).toMonoidHom).map
        (orbitProfileProductAction p.addC2.multiplicity criticalActionSubgroup) := rfl
  rw [hK, himage, Subgroup.card_map_of_injective
      (orbitProfileProductAction_injective p.addC2.multiplicity criticalActionSubgroup),
    Subgroup.card_map_of_injective (criticalAddC2ProductEquiv p).injective]
  exact oddMarkerContraction_map_card (criticalOriginalProduct_pow_four p) H.1 H.2.1

/-- The fixed-point sector: the order sums of the critical models. -/
theorem oddSingletonModel_orderSum (s : ℕ) (p : CriticalProfile) :
    ∑ᶠ K : OddCriticalModelSubgroups false p, (Nat.card K.1 : ℝ) ^ s =
      ∑ᶠ K : CriticalModelSubgroups p, (Nat.card K.1 : ℝ) ^ s := by
  rw [← finsum_comp_equiv (oddSingletonModelEquiv p)
    (f := fun K : CriticalModelSubgroups p => (Nat.card K.1 : ℝ) ^ s)]
  apply finsum_congr
  intro K
  rw [oddSingletonModelEquiv_card]

/-- The `S_3` sector: `3^s` times the order sums of the critical models with one more `C_2`. -/
theorem oddS3Model_orderSum (s : ℕ) (p : CriticalProfile) :
    ∑ᶠ K : OddCriticalModelSubgroups true p, (Nat.card K.1 : ℝ) ^ s =
      3 ^ s * ∑ᶠ K : CriticalModelSubgroups p.addC2, (Nat.card K.1 : ℝ) ^ s := by
  rw [← finsum_comp_equiv (oddS3ModelEquiv p)
    (f := fun K : CriticalModelSubgroups p.addC2 => (Nat.card K.1 : ℝ) ^ s), ← smul_eq_mul,
    smul_finsum]
  apply finsum_congr
  intro K
  rw [oddS3ModelEquiv_card, smul_eq_mul, Nat.cast_mul, mul_pow]
  norm_num

/-! ### The relative error -/

theorem weightedBenchmark_odd (s R : ℕ) (hR : 0 < R) :
    weightedBenchmark s (2 * R + 1) = ((2 * R + 1).factorial : ℝ) *
      ((weightedGaussianSum s R : ℝ) * orderProfileCoefficient s R +
        3 ^ s / 6 * ((weightedGaussianSum s R : ℝ) * orderProfileCoefficient s (R - 1))) := by
  rw [orderProfileCoefficient_eq, orderProfileCoefficient_eq]
  have hh : halfDegree (2 * R + 1) = R := by unfold halfDegree; omega
  have hp : parity (2 * R + 1) = 1 := by unfold parity; omega
  unfold weightedBenchmark weightedParityCoefficient
  rw [hh, hp]
  simp only [hR, and_self, ↓reduceIte]
  push_cast
  ring

theorem CriticalProfile.addC2_kernelRank (p : CriticalProfile) :
    p.addC2.kernelRank = p.kernelRank := rfl

/-- The critical order moment at an odd degree `2R+1` is the weighted benchmark up to a factor
`1 + O(2^{-3R/16})`. -/
theorem oddCriticalOrderMoment_relative_error (s : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ R : ℕ, 1 ≤ R →
      |criticalOrderMomentRatio s (2 * R + 1) - 1| ≤ A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) := by
  obtain ⟨Ap, hAp, hpert⟩ := perturbedOrderCoefficient_le s
  have hκ := canonicalOrderConstant_pos s
  have hν := noncanonicalOrderConstant_pos s
  set A : ℝ := canonicalOrderConstant s * 512 + noncanonicalOrderConstant s * Ap * 2
  refine ⟨A, by positivity, ?_⟩
  intro R hR
  have hR0 : 0 < R := hR
  set G : ℝ := (weightedGaussianSum s R : ℝ)
  have hG : 0 < G := by
    show (0 : ℝ) < (weightedGaussianSum s R : ℝ)
    exact_mod_cast weightedGaussianSum_pos s R
  set M : CriticalProfile → ℝ := fun p => ∑ᶠ K : CriticalModelSubgroups p, (Nat.card K.1 : ℝ) ^ s
  set δ : ℝ := canonicalOrderConstant s * (R : ℝ) ^ 2 * (2 : ℝ) ^ (-(R : ℝ) / 2)
  have hδ := canonicalOrderError_le s R
  set E : ℝ := (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16)
  have hE : 0 < E := by positivity
  -- the fixed-point sector
  have hfixed := profileSector_relative_error s R M hG hpert (δ := δ)
    (fun p hp => by
      have hrank : p.rank = R := (mem_criticalProfiles R p).mp hp
      have h := criticalModelOrderSum_relative_error s p (by rw [hrank]; exact hR)
      rw [hrank, ← div_div] at h
      exact h)
  -- the `S_3` sector
  have hmarked := profileSector_relative_error s (R - 1) (fun p => M p.addC2) hG hpert (δ := δ)
    (fun p hp => by
      have hrank : p.addC2.rank = R := by
        rw [CriticalProfile.addC2_rank, (mem_criticalProfiles _ p).mp hp]
        omega
      have h := criticalModelOrderSum_relative_error s p.addC2 (by rw [hrank]; exact hR)
      rw [hrank, ← div_div, CriticalProfile.addC2_kernelRank] at h
      apply h.trans
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ hν.le
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      simp only [CriticalProfile.addC2, Nat.cast_add, Nat.cast_one]
      linarith)
  have hshift : (2 : ℝ) ^ (-(3 * ((R - 1 : ℕ) : ℝ)) / 16) ≤ 2 * E := by
    have hcast : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    calc
      _ ≤ (2 : ℝ) ^ (1 + -(3 * (R : ℝ)) / 16) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hcast]; linarith)
      _ = _ := by rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  have hbound : ∀ k : ℕ, (2 : ℝ) ^ (-(3 * (k : ℝ)) / 16) ≤ 2 * E →
      δ + noncanonicalOrderConstant s * Ap * (2 : ℝ) ^ (-(3 * (k : ℝ)) / 16) ≤ A * E := by
    intro k hk
    have h1 : noncanonicalOrderConstant s * Ap * (2 : ℝ) ^ (-(3 * (k : ℝ)) / 16) ≤
        noncanonicalOrderConstant s * Ap * (2 * E) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    calc
      _ ≤ canonicalOrderConstant s * 512 * E + noncanonicalOrderConstant s * Ap * (2 * E) :=
        add_le_add hδ h1
      _ = _ := by ring
  have hE2 : E ≤ 2 * E := by linarith
  have hratio : criticalOrderMomentRatio s (2 * R + 1) =
      ((∑ p : criticalProfiles R, (p.1.weight : ℝ) * M p.1) +
        3 ^ s / 6 * (∑ p : criticalProfiles (R - 1), (p.1.weight : ℝ) * M p.1.addC2)) /
      (G * orderProfileCoefficient s R + 3 ^ s / 6 * (G * orderProfileCoefficient s (R - 1))) := by
    unfold criticalOrderMomentRatio
    rw [criticalOrderMoment_odd, oddCritical_orderSum s R hR0, weightedBenchmark_odd s R hR0]
    have hf : ((2 * R + 1).factorial : ℝ) ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ hf]
    congr 1
    simp only [oddSingletonModel_orderSum, oddS3Model_orderSum, M]
    rw [Finset.sum_div, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hratio]
  apply relative_error_weighted_pair
    (mul_pos hG (by rw [orderProfileCoefficient_eq]; exact_mod_cast
      weightedCriticalCoefficient_pos s R))
    (mul_pos hG (by rw [orderProfileCoefficient_eq]; exact_mod_cast
      weightedCriticalCoefficient_pos s (R - 1))) (by positivity)
  · exact hfixed.trans (hbound R hE2)
  · exact hmarked.trans (hbound (R - 1) hshift)

end SymmetricSubgroupAsymptotics.OrderMoments

end
