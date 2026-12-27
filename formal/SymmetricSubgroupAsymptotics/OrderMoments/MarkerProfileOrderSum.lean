module

public import SymmetricSubgroupAsymptotics.OrderMoments.MarkerPhysicalOrderSum
public import SymmetricSubgroupAsymptotics.OrderMoments.OrderMomentAssembly
public import SymmetricSubgroupAsymptotics.Markers.RepeatedMarkerAggregateProfile

@[expose] public section

/-!
# Order weights in the complete marker profiles

The weighted forms of the fixed-point extraction
(`OrbitProfileSingletonExtraction.card_physical_rat`), the fixed-profile marker bound
(`RepeatedMarkerFixedProfileBound.card_physical_le`), the complete profile bound
(`RepeatedMarkerCompleteProfile.card_restricted_le`), and the aggregate bound
(`RepeatedMarkerAggregateProfile.card_family_le`). The last one bounds the marker family
weighted by `|H|^s` by `3^{sg}` times the old coefficients against the order moments of the
targets.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

theorem card_productFull {ι : Type} {Ω : ι → Type} (m : ι → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Ω i)))
    (H : {H : Subgroup (OrbitProfileProductGroup m U) // OrbitProfileProductFull m U H}) :
    Nat.card (orbitProfileProductFullEquiv m U H).1 = Nat.card H.1 :=
  Subgroup.card_map_of_injective (orbitProfileProductAction_injective m U)

theorem card_productFull_symm {ι : Type} {Ω : ι → Type} (m : ι → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Ω i)))
    (K : {K : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) // OrbitProfileFull U 1 K}) :
    Nat.card ((orbitProfileProductFullEquiv m U).symm K).1 = Nat.card K.1 :=
  card_comap_of_le_range (orbitProfileProductAction_injective m U)
    (orbitProfileFull_le_product_range K.2)

section Singleton

open OrbitProfileSingletonExtraction

variable {α : Type} [Fintype α] (Ω : α → Type)
    [∀ a, Fintype (Ω a)] [∀ a, Nonempty (Ω a)]
    (m : α → ℕ) (U : ∀ a, Subgroup (Equiv.Perm (Ω a)))

theorem card_fullModel (f : ℕ)
    (K : {H : Subgroup (Equiv.Perm (ModelPoints Ω m f)) // OrbitProfileFull (action Ω U) 1 H}) :
    Nat.card (fullModelEquiv Ω m U f K).1 = Nat.card K.1 := by
  change Nat.card (orbitProfileProductFullEquiv m U
    (fullProductEquiv Ω m U f ((orbitProfileProductFullEquiv _ _).symm K))).1 = _
  rw [card_productFull]
  change Nat.card (Subgroup.map (productEquiv Ω m U f).toMonoidHom
    ((orbitProfileProductFullEquiv _ _).symm K).1) = _
  rw [Subgroup.card_map_of_injective (f := (productEquiv Ω m U f).toMonoidHom)
    (productEquiv Ω m U f).injective, card_productFull_symm]

theorem remainingDenominator_pos : (0 : ℚ) < remainingDenominator Ω m U := by
  apply Finset.prod_pos
  intro a _
  exact mul_pos (pow_pos (Nat.cast_pos.mpr Nat.card_pos) _)
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- The weighted form of `OrbitProfileSingletonExtraction.card_physical_rat`. -/
theorem singleton_orderSum (f : ℕ) {X Y : Type}
    (sourceChart : ModelPoints Ω m f ≃ X)
    (remainingChart : OrbitProfilePoints Ω m ≃ Y)
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (hdegree : ∀ a, Fintype.card (Ω a) ≠ 1) (s : ℕ) :
    ∑ᶠ H : FullOrbitProfileOn (points Ω) (OrbitProfileSingletonExtraction.multiplicity m f) (action Ω U) X,
        (Nat.card H.1 : ℝ) ^ s =
      ((f + remainingDegree Ω m).factorial : ℝ) /
        ((remainingDegree Ω m).factorial * f.factorial) *
          ∑ᶠ H : FullOrbitProfileOn Ω m U Y, (Nat.card H.1 : ℝ) ^ s := by
  have hs := fullOrbitProfileOn_orderSum (OrbitProfileSingletonExtraction.multiplicity m f) (action Ω U) sourceChart
    (action_transitive Ω U htrans) (action_separated Ω U hsep hdegree) s
  have ht := fullOrbitProfileOn_orderSum m U remainingChart htrans hsep s
  have hden := congrArg (fun x : ℚ => (x : ℝ)) (denominator Ω m U f)
  push_cast at hden
  have hrem : (∏ a, (Nat.card (Subgroup.normalizer (U a : Set (Equiv.Perm (Ω a)))) : ℝ) ^ m a *
      ((m a).factorial : ℝ)) = (remainingDenominator Ω m U : ℝ) := by
    unfold remainingDenominator
    push_cast
    rfl
  have hmodel : ∑ᶠ K : {K // OrbitProfileFull (m := OrbitProfileSingletonExtraction.multiplicity m f) (action Ω U) 1 K},
      (Nat.card K.1 : ℝ) ^ s = ∑ᶠ K : {K // OrbitProfileFull (m := m) U 1 K},
        (Nat.card K.1 : ℝ) ^ s := by
    calc
      _ = ∑ᶠ K : {K // OrbitProfileFull (m := OrbitProfileSingletonExtraction.multiplicity m f) (action Ω U) 1 K},
          (Nat.card (fullModelEquiv Ω m U f K).1 : ℝ) ^ s :=
        finsum_congr fun K => by rw [card_fullModel]
      _ = _ := finsum_comp_equiv (fullModelEquiv Ω m U f)
        (f := fun K : {K // OrbitProfileFull (m := m) U 1 K} => (Nat.card K.1 : ℝ) ^ s)
  rw [degree Ω m f, hden, hmodel] at hs
  rw [hrem] at ht
  rw [hs, ht]
  have hf : (f.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero f)
  have hd : ((remainingDegree Ω m).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hE : (remainingDenominator Ω m U : ℝ) ≠ 0 := by
    exact_mod_cast (remainingDenominator_pos Ω m U).ne'
  change ((f + remainingDegree Ω m).factorial : ℝ) * _ /
      (f.factorial * (remainingDenominator Ω m U : ℝ)) =
    ((f + remainingDegree Ω m).factorial : ℝ) /
      ((remainingDegree Ω m).factorial * f.factorial) *
      (((remainingDegree Ω m).factorial : ℝ) * _ / (remainingDenominator Ω m U : ℝ))
  field_simp [hf, hd, hE] <;> ring

end Singleton

section Fixed

open RepeatedMarkerMergedProfile RepeatedMarkerFixedProfileBound

variable {α : Type} [Fintype α] (Ω : α → Type)
    [∀ a, Fintype (Ω a)] [∀ a, Nonempty (Ω a)]
    (m : α → ℕ) (U : ∀ a, Subgroup (Equiv.Perm (Ω a)))

theorem exteriorDenominator_pos' : (0 : ℚ) < exteriorDenominator Ω m U := by
  apply Finset.prod_pos
  intro a _
  exact mul_pos (pow_pos (Nat.cast_pos.mpr Nat.card_pos) _)
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

private theorem weight_identity (n d g p q : ℕ) (T H C E : ℝ) (hE : E ≠ 0) :
    (n.factorial : ℝ) * (T * ((g.factorial : ℝ) * H * C)) /
        ((6 : ℝ) ^ g * g.factorial * ((2 : ℝ) ^ p * p.factorial * E)) =
      T * (((n.factorial : ℝ) / d.factorial) * ((2 : ℝ) ^ q * H / (6 : ℝ) ^ g) *
        (((q + p).factorial : ℝ) / p.factorial) *
        ((d.factorial : ℝ) * C / ((2 : ℝ) ^ (q + p) * (q + p).factorial * E))) := by
  have hfact (a : ℕ) : (a.factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have h2 (a : ℕ) : (2 : ℝ) ^ a ≠ 0 := pow_ne_zero _ (by norm_num)
  have h6 : (6 : ℝ) ^ g ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [pow_add]
  field_simp [hfact, h2, h6, hE] <;> ring

/-- The weighted form of `RepeatedMarkerFixedProfileBound.card_physical_le`. -/
theorem fixed_orderSum_le (p g : ℕ) {X : Type}
    (chart : RepeatedOddMarkerPhysicalProfile.ModelPoints (points Ω)
      (RepeatedMarkerMergedProfile.multiplicity m p) g ≃ X)
    (hU : ∀ a, IsPGroup 2 (U a))
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (hdegree : ∀ a, Fintype.card (Ω a) ≠ 2) (s : ℕ) :
    ∑ᶠ H : OriginalFamily Ω m U p g X, (Nat.card H.1 : ℝ) ^ s ≤
      (3 : ℝ) ^ (s * g) * ∑ q : RepeatedMarkerPresentationSum.Width (ι := Fin g),
        (((3 * g + (2 * p + exteriorDegree Ω m)).factorial : ℝ) /
          (2 * (q.1 + p) + exteriorDegree Ω m).factorial) *
        ((2 : ℝ) ^ q.1 *
          (RepeatedMarkerAllocationWeights.markerProfileSum (Q := Fin q.1) g : ℝ) /
          (6 : ℝ) ^ g) * (((q.1 + p).factorial : ℝ) / p.factorial) *
          ∑ᶠ K : CollapsedFamily Ω m U p q.1, (Nat.card K.1 : ℝ) ^ s := by
  have h1 := marker_physical_orderSum (points Ω) (RepeatedMarkerMergedProfile.multiplicity m p)
    (action Ω U) g chart (action_transitive Ω U htrans) (action_separated Ω U hsep hdegree)
    (RepeatedOddMarkerPhysicalBinary.exteriorDegree_ne_three _ _
      (action_isPGroup Ω U hU) (action_transitive Ω U htrans)) s
  have hden := congrArg (fun x : ℚ => (x : ℝ)) (denominator Ω m U p)
  push_cast at hden
  have hden' : (RepeatedOddMarkerPhysicalProfile.exteriorDenominator (points Ω)
      (RepeatedMarkerMergedProfile.multiplicity m p) (action Ω U) : ℝ) =
      (2 : ℝ) ^ p * p.factorial * (exteriorDenominator Ω m U : ℝ) := by
    rw [← hden]
    unfold RepeatedOddMarkerPhysicalProfile.exteriorDenominator
    push_cast
    rfl
  rw [degree Ω m p, hden'] at h1
  have h2 := MarkerImage.familyOrderSum_le_factored
    (orbitProfileProduct_isPGroup (RepeatedMarkerMergedProfile.multiplicity m p) (action Ω U)
      (action_isPGroup Ω U hU))
    (Allowed Ω m U p g) (ImagePredicate Ω m U p g) (present_allowed Ω m U p g) s
  have h3 : (3 : ℝ) ^ (s * Fintype.card (Fin g)) = (3 : ℝ) ^ (s * g) := by
    rw [Fintype.card_fin]
  rw [h3] at h2
  have hE : (exteriorDenominator Ω m U : ℝ) ≠ 0 := by
    exact_mod_cast (exteriorDenominator_pos' Ω m U).ne'
  rw [h1]
  calc
    _ ≤ ((3 * g + (2 * p + exteriorDegree Ω m)).factorial : ℝ) *
        ((3 : ℝ) ^ (s * g) * ∑ q : RepeatedMarkerPresentationSum.Width (ι := Fin g),
          (g.factorial : ℝ) *
            (RepeatedMarkerAllocationWeights.markerProfileSum (Q := Fin q.1) g : ℝ) *
            ∑ᶠ Y : CollapsedModel Ω m U p q.1, (Nat.card Y.1 : ℝ) ^ s) /
        ((6 : ℝ) ^ g * g.factorial * ((2 : ℝ) ^ p * p.factorial *
          (exteriorDenominator Ω m U : ℝ))) := by
      apply div_le_div_of_nonneg_right _ (by
        have := exteriorDenominator_pos' Ω m U
        positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply h2.trans_eq
      congr 1
      apply Finset.sum_congr rfl
      intro q _
      rw [RepeatedMarkerPresentationSum.allocationSum_fin_eq]
      push_cast
      rfl
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro q _
      rw [collapsed_orderSum Ω m U p q.1 htrans hsep hdegree s]
      exact weight_identity _ _ g p q.1 _ _ _ _ hE

end Fixed

end SymmetricSubgroupAsymptotics.OrderMoments

end
