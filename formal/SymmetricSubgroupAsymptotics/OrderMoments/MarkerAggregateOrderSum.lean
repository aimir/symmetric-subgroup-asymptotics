module

public import SymmetricSubgroupAsymptotics.OrderMoments.MarkerProfileOrderSum

@[expose] public section

/-!
# Order weights in the aggregate marker families

The weighted forms of `RepeatedMarkerCompleteProfile.card_restricted_le` and
`RepeatedMarkerAggregateProfile.card_family_le`. A marker family weighted by `|H|^s` is at
most `3^{sg}` times the old coefficients against the order moments of the targets
(`family_orderSum_le`). The disjoint merged-profile families inject into all subgroups of
the target, so they cost one order moment per retained width (`merged_orderSum_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

section Complete

open RepeatedMarkerCompleteProfile

variable {α : Type} [Fintype α] (Ω : α → Type)
    [∀ a, Fintype (Ω a)] [∀ a, Nonempty (Ω a)]
    (m : α → ℕ) (U : ∀ a, Subgroup (Equiv.Perm (Ω a)))

/-- The weighted form of `RepeatedMarkerCompleteProfile.card_restricted_le`. -/
theorem complete_orderSum_le (p g f : ℕ) {X : Type}
    (chart : ModelPoints Ω m p g f ≃ X)
    (hU : ∀ a, IsPGroup 2 (U a))
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (hdegreeOne : ∀ a, Fintype.card (Ω a) ≠ 1)
    (hdegreeTwo : ∀ a, Fintype.card (Ω a) ≠ 2)
    (P : Subgroup (Equiv.Perm X) → Prop) (s : ℕ) :
    ∑ᶠ H : {H : Family Ω m U p g f X // P H.1}, (Nat.card H.1.1 : ℝ) ^ s ≤
      (3 : ℝ) ^ (s * g) * ∑ q : RepeatedMarkerPresentationSum.Width (ι := Fin g),
        ((sourceDegree Ω m p g f).factorial : ℝ) /
          (2 * (q.1 + p) + RepeatedMarkerMergedProfile.exteriorDegree Ω m).factorial *
        ((2 : ℝ) ^ q.1 *
          (RepeatedMarkerAllocationWeights.markerProfileSum (Q := Fin q.1) g : ℝ) /
          ((6 : ℝ) ^ g * f.factorial)) * (((q.1 + p).factorial : ℝ) / p.factorial) *
          ∑ᶠ K : RepeatedMarkerFixedProfileBound.CollapsedFamily Ω m U p q.1,
            (Nat.card K.1 : ℝ) ^ s := by
  letI : Finite X := Finite.of_equiv _ chart
  letI : Finite (Family Ω m U p g f X) := by
    unfold Family FullOrbitProfileOn
    infer_instance
  have hsub : ∑ᶠ H : {H : Family Ω m U p g f X // P H.1}, (Nat.card H.1.1 : ℝ) ^ s ≤
      ∑ᶠ H : Family Ω m U p g f X, (Nat.card H.1 : ℝ) ^ s :=
    finsum_le_of_injective Subtype.val_injective (fun _ => by positivity) (fun _ => le_rfl)
  have hs := singleton_orderSum (MovingPoints Ω) (MovingMultiplicity m p g) (MovingAction Ω U) f
    chart (Equiv.refl _) (moving_transitive Ω U htrans)
    (moving_separated Ω U hU htrans hsep hdegreeTwo) (moving_degree_ne_one Ω hdegreeOne) s
  rw [moving_degree Ω m p g] at hs
  have hm := fixed_orderSum_le Ω m U p g (Equiv.refl _) hU htrans hsep hdegreeTwo s
  refine hsub.trans (hs.trans_le ?_)
  apply (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  have hfact (n : ℕ) : (n.factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h6 : (6 : ℝ) ^ g ≠ 0 := pow_ne_zero _ (by norm_num)
  unfold sourceDegree
  field_simp [hfact, h6] <;> ring

end Complete

section Aggregate

open RepeatedMarkerAggregateProfile

variable {α : Type} [Fintype α] (Ω : α → Type)
    [∀ a, Fintype (Ω a)] [∀ a, Nonempty (Ω a)]
    (U : ∀ a, Subgroup (Equiv.Perm (Ω a)))

/-- The weighted form of `RepeatedMarkerAggregateProfile.collapsed_card_eq`. -/
theorem collapsed_orderSum_eq (r q : ℕ) (t : Profile (α := α))
    (ht : 2 * t.1 + RepeatedMarkerMergedProfile.exteriorDegree Ω t.2 = 2 * r) (s : ℕ) :
    ∑ᶠ K : RepeatedMarkerFixedProfileBound.CollapsedFamily Ω t.2 U t.1 q,
        (Nat.card K.1 : ℝ) ^ s =
      ∑ᶠ K : RepeatedMarkerMergedProfileSum.Family Ω U q (targetDegree r q) t,
        (Nat.card K.1 : ℝ) ^ s := by
  let P := OrbitProfileReindexedProduct.modelPredicate
    (RepeatedMarkerMergedProfile.multiplicity t.2 (q + t.1))
    (RepeatedMarkerMergedProfile.action Ω U) (fun _ => True)
  let A := assembledOrbitProfileEquivOn P (Equiv.refl _)
  let B := assembledOrbitProfileEquivOn P (targetChart Ω r q t ht)
  calc
    _ = ∑ᶠ K : RepeatedMarkerFixedProfileBound.CollapsedFamily Ω t.2 U t.1 q,
        (Nat.card (B (A.symm K)).1 : ℝ) ^ s := by
      apply finsum_congr
      intro K
      have h1 : Nat.card K.1 = Nat.card (A.symm K).1 := by
        calc
          Nat.card K.1 = Nat.card (A (A.symm K)).1 := by rw [Equiv.apply_symm_apply]
          _ = _ := card_relabelSubgroup (Equiv.refl _) (A.symm K).1
      have h2 : Nat.card (B (A.symm K)).1 = Nat.card (A.symm K).1 :=
        card_relabelSubgroup (targetChart Ω r q t ht) (A.symm K).1
      rw [h1, h2]
    _ = _ := finsum_comp_equiv (A.symm.trans B)
      (f := fun K : RepeatedMarkerMergedProfileSum.Family Ω U q (targetDegree r q) t =>
        (Nat.card K.1 : ℝ) ^ s)

/-- The weighted form of `RepeatedMarkerMergedProfileSum.sum_card_le_subgroupCount`: the
merged-profile families cost one order moment of the target. -/
theorem merged_orderSum_le (q d : ℕ) (S : Finset (Profile (α := α)))
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (hdegree : ∀ a, Fintype.card (Ω a) ≠ 2) (s : ℕ) :
    ∑ t : S, ∑ᶠ K : RepeatedMarkerMergedProfileSum.Family Ω U q d t.1,
        (Nat.card K.1 : ℝ) ^ s ≤ orderMoment s d := by
  letI : ∀ t : S, Finite (RepeatedMarkerMergedProfileSum.Family Ω U q d t.1) := fun t => by
    unfold RepeatedMarkerMergedProfileSum.Family OrbitProfileReindexedProduct.PhysicalFamily
      AssembledOrbitProfileOn
    infer_instance
  rw [← finsum_eq_sum_of_fintype]
  unfold orderMoment
  calc
    ∑ᶠ t : S, ∑ᶠ K : RepeatedMarkerMergedProfileSum.Family Ω U q d t.1,
        (Nat.card K.1 : ℝ) ^ s =
        ∑ᶠ z : (Σ t : S, RepeatedMarkerMergedProfileSum.Family Ω U q d t.1),
          (Nat.card z.2.1 : ℝ) ^ s :=
      (finsum_sigma_eq (fun z : (Σ t : S, RepeatedMarkerMergedProfileSum.Family Ω U q d t.1) =>
        (Nat.card z.2.1 : ℝ) ^ s)).symm
    _ ≤ _ := finsum_le_of_injective
      (RepeatedMarkerMergedProfileSum.profileEmbedding Ω U q d S htrans hsep hdegree).injective
      (fun _ => by positivity) (fun _ => le_rfl)

/-- The weighted form of `RepeatedMarkerAggregateProfile.source_card_le`. -/
theorem source_orderSum_le (r g f : ℕ) (t : Profile (α := α))
    (ht : 2 * t.1 + RepeatedMarkerMergedProfile.exteriorDegree Ω t.2 = 2 * r)
    (hU : ∀ a, IsPGroup 2 (U a))
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (hdegreeOne : ∀ a, Fintype.card (Ω a) ≠ 1)
    (hdegreeTwo : ∀ a, Fintype.card (Ω a) ≠ 2)
    (P : Subgroup (Equiv.Perm (Fin (totalDegree r g f))) → Prop) (s : ℕ) :
    ∑ᶠ K : RestrictedSource Ω U r g f P t, (Nat.card K.1.1 : ℝ) ^ s ≤
      (3 : ℝ) ^ (s * g) * ∑ q : RepeatedMarkerPresentationSum.Width (ι := Fin g),
        (coefficient r g f q.1 : ℝ) *
          ∑ᶠ K : RepeatedMarkerMergedProfileSum.Family Ω U q.1 (targetDegree r q.1) t,
            (Nat.card K.1 : ℝ) ^ s := by
  have h := complete_orderSum_le Ω t.2 U t.1 g f (sourceChart Ω r g f t ht) hU htrans hsep
    hdegreeOne hdegreeTwo P s
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro q _
  have hs : RepeatedMarkerCompleteProfile.sourceDegree Ω t.2 t.1 g f = totalDegree r g f := by
    unfold RepeatedMarkerCompleteProfile.sourceDegree totalDegree
    rw [ht]
  have hd : 2 * (q.1 + t.1) + RepeatedMarkerMergedProfile.exteriorDegree Ω t.2 =
      targetDegree r q.1 := by
    unfold targetDegree
    omega
  rw [hs, hd, collapsed_orderSum_eq Ω U r q.1 t ht s]
  have hF : 0 ≤ ∑ᶠ K : RepeatedMarkerMergedProfileSum.Family Ω U q.1 (targetDegree r q.1) t,
      (Nat.card K.1 : ℝ) ^ s := finsum_nonneg fun _ => by positivity
  apply mul_le_mul_of_nonneg_right _ hF
  have hratio := MarkerMergedFactorial.ratio_le_descFactorial_real t.1 q.1 (r + q.1) (by omega)
  rw [Nat.add_comm t.1 q.1] at hratio
  have hH : (0 : ℝ) ≤
      (RepeatedMarkerAllocationWeights.markerProfileSum (Q := Fin q.1) g : ℝ) := by
    exact_mod_cast RepeatedMarkerOrdinaryTarget.markerProfileSum_nonneg g q.1
  unfold coefficient
  push_cast
  exact mul_le_mul_of_nonneg_left hratio (by positivity)

/-- The weighted form of `RepeatedMarkerAggregateProfile.card_family_le`. -/
theorem family_orderSum_le (r g f : ℕ) (S : Finset (Profile (α := α)))
    (hsize : ∀ t ∈ S, 2 * t.1 + RepeatedMarkerMergedProfile.exteriorDegree Ω t.2 = 2 * r)
    (hU : ∀ a, IsPGroup 2 (U a))
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (hdegreeOne : ∀ a, Fintype.card (Ω a) ≠ 1)
    (hdegreeTwo : ∀ a, Fintype.card (Ω a) ≠ 2)
    (P : Subgroup (Equiv.Perm (Fin (totalDegree r g f))) → Prop) (s : ℕ) :
    ∑ᶠ H : Family Ω U r g f S P, (Nat.card H.1 : ℝ) ^ s ≤
      (3 : ℝ) ^ (s * g) * ∑ q : RepeatedMarkerPresentationSum.Width (ι := Fin g),
        (coefficient r g f q.1 : ℝ) * orderMoment s (targetDegree r q.1) := by
  letI : ∀ t : S, Finite (RestrictedSource Ω U r g f P t.1) := fun t => by
    unfold RestrictedSource Source RepeatedMarkerCompleteProfile.Family FullOrbitProfileOn
    infer_instance
  let decode : (Σ t : S, RestrictedSource Ω U r g f P t.1) → Family Ω U r g f S P :=
    fun z => ⟨z.2.1.1, z.1, z.2, rfl⟩
  have hd : Function.Surjective decode := by
    rintro ⟨H, t, K, hK⟩
    exact ⟨⟨t, K⟩, Subtype.ext hK⟩
  have hcover : ∑ᶠ H : Family Ω U r g f S P, (Nat.card H.1 : ℝ) ^ s ≤
      ∑ t : S, ∑ᶠ K : RestrictedSource Ω U r g f P t.1, (Nat.card K.1.1 : ℝ) ^ s := by
    rw [← finsum_eq_sum_of_fintype]
    calc
      _ ≤ ∑ᶠ z : (Σ t : S, RestrictedSource Ω U r g f P t.1), (Nat.card z.2.1.1 : ℝ) ^ s :=
        finsum_le_of_surjective hd (fun _ => by positivity) (fun _ => le_rfl)
      _ = _ := finsum_sigma_eq _
  apply hcover.trans
  calc
    _ ≤ ∑ t : S, (3 : ℝ) ^ (s * g) *
        ∑ q : RepeatedMarkerPresentationSum.Width (ι := Fin g),
          (coefficient r g f q.1 : ℝ) *
            ∑ᶠ K : RepeatedMarkerMergedProfileSum.Family Ω U q.1 (targetDegree r q.1) t.1,
              (Nat.card K.1 : ℝ) ^ s :=
      Finset.sum_le_sum fun t _ => source_orderSum_le Ω U r g f t.1 (hsize t.1 t.2) hU htrans
        hsep hdegreeOne hdegreeTwo P s
    _ = (3 : ℝ) ^ (s * g) * ∑ q : RepeatedMarkerPresentationSum.Width (ι := Fin g),
        (coefficient r g f q.1 : ℝ) *
          ∑ t : S, ∑ᶠ K : RepeatedMarkerMergedProfileSum.Family Ω U q.1 (targetDegree r q.1) t.1,
            (Nat.card K.1 : ℝ) ^ s := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro q _
      exact (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro q _
      apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast coefficient_nonneg r g f q.1)
      exact merged_orderSum_le Ω U q.1 (targetDegree r q.1) S htrans hsep hdegreeTwo s

end Aggregate

end SymmetricSubgroupAsymptotics.OrderMoments

end
