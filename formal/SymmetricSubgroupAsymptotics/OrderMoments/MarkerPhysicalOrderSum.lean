module

public import SymmetricSubgroupAsymptotics.OrderMoments.MarkerImageOrderSum
public import SymmetricSubgroupAsymptotics.Markers.RepeatedMarkerFixedProfileBound

@[expose] public section

/-!
# Order weights in the physical marker counts

The physical families of the marker chain are counted from their model subgroups by the
orbit-profile count. The model subgroups correspond to the marker image family, and the
collapsed models to the collapsed physical families, by maps and comaps along injective
homomorphisms. So each count holds with every subgroup weighted by `|H|^s`:
`collapsed_orderSum` is the weighted `RepeatedMarkerFixedProfileBound.collapsed_card`, and
`marker_physical_orderSum` the weighted `RepeatedOddMarkerPhysicalProfile.card_physical_rat`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

theorem card_comap_of_le_range {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Injective f) {K : Subgroup H} (hK : K ≤ f.range) :
    Nat.card (K.comap f) = Nat.card K := by
  rw [← Subgroup.card_map_of_injective hf, Subgroup.map_comap_eq_self hK]

namespace Reindexed

open OrbitProfileReindexedProduct

variable {ι G : Type} {Ω : ι → Type} [Group G]
    (m : ι → ℕ) (U : ∀ i, Subgroup (Equiv.Perm (Ω i)))
    (e : G ≃* OrbitProfileProductGroup m U)
    (P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop)

theorem card_image (Y : Subgroup G) : Nat.card (image m U e Y) = Nat.card Y := by
  unfold image
  rw [Subgroup.card_map_of_injective (orbitProfileProductAction_injective m U),
    Subgroup.card_map_of_injective (f := e.toMonoidHom) e.injective]

theorem model_orderSum (s : ℕ) :
    ∑ᶠ K : {K // modelPredicate m U P K}, (Nat.card K.1 : ℝ) ^ s =
      ∑ᶠ Y : ModelFamily m U e P, (Nat.card Y.1 : ℝ) ^ s := by
  have h := finsum_comp_equiv (modelEquiv m U e P)
    (f := fun K : {K // modelPredicate m U P K} => (Nat.card K.1 : ℝ) ^ s)
  rw [← h]
  exact finsum_congr fun Y => by rw [modelEquiv_original, card_image]

/-- The weighted form of `OrbitProfileReindexedProduct.card_physical_rat`. -/
theorem physical_orderSum [Fintype ι] [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] {X : Type}
    (chart : OrbitProfilePoints Ω m ≃ X) (hP : OrbitProfileFamilyNatural Ω m U P)
    (htrans : ∀ i (x y : Ω i), ∃ u : U i, (u : Equiv.Perm (Ω i)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U) (s : ℕ) :
    ∑ᶠ H : PhysicalFamily m U P X, (Nat.card H.1 : ℝ) ^ s =
      ((∑ i, m i * Fintype.card (Ω i)).factorial : ℝ) *
        (∑ᶠ Y : ModelFamily m U e P, (Nat.card Y.1 : ℝ) ^ s) /
        (∏ i, (Nat.card (Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i)))) : ℝ) ^ m i *
          (m i).factorial) := by
  rw [← model_orderSum m U e P s]
  exact assembledOrbitProfileOn_invariantSum chart (fun K hK => hK.1)
    (modelPredicate_natural m U P hP) htrans hsep (orderWeight_isGroupInvariant s)

end Reindexed

section Marker

variable {α : Type} [Fintype α] (Ω : α → Type)
    [∀ a, Fintype (Ω a)] [∀ a, Nonempty (Ω a)]
    (m : α → ℕ) (U : ∀ a, Subgroup (Equiv.Perm (Ω a)))

/-- The weighted form of `RepeatedMarkerFixedProfileBound.collapsed_card`. -/
theorem collapsed_orderSum (p q : ℕ)
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (hdegree : ∀ a, Fintype.card (Ω a) ≠ 2) (s : ℕ) :
    ∑ᶠ K : RepeatedMarkerFixedProfileBound.CollapsedFamily Ω m U p q, (Nat.card K.1 : ℝ) ^ s =
      ((2 * (q + p) + RepeatedMarkerMergedProfile.exteriorDegree Ω m).factorial : ℝ) *
        (∑ᶠ Y : RepeatedMarkerFixedProfileBound.CollapsedModel Ω m U p q,
          (Nat.card Y.1 : ℝ) ^ s) /
        ((2 : ℝ) ^ (q + p) * (q + p).factorial *
          (RepeatedMarkerMergedProfile.exteriorDenominator Ω m U : ℝ)) := by
  have h := Reindexed.physical_orderSum (RepeatedMarkerMergedProfile.multiplicity m (q + p))
    (RepeatedMarkerMergedProfile.action Ω U) (RepeatedMarkerMergedProfile.retainedChart Ω m U q p)
    (fun _ => True) (Equiv.refl _) (by intro w hw K hK; trivial)
    (RepeatedMarkerMergedProfile.action_transitive Ω U htrans)
    (RepeatedMarkerMergedProfile.action_separated Ω U hsep hdegree) s
  have hden := congrArg (fun x : ℚ => (x : ℝ))
    (RepeatedMarkerMergedProfile.denominator Ω m U (q + p))
  push_cast at hden
  rw [RepeatedMarkerMergedProfile.degree Ω m (q + p), hden] at h
  exact h

/-- Each full model subgroup and its marker image subgroup have the same order. -/
theorem card_modelImage (g : ℕ)
    (K : {K : Subgroup (Equiv.Perm (RepeatedOddMarkerPhysicalProfile.ModelPoints Ω m g)) //
      OrbitProfileFull (RepeatedOddMarkerPhysicalProfile.action Ω U) 1 K}) :
    Nat.card (RepeatedOddMarkerPhysicalProfile.modelImageEquiv Ω m U g K).1 = Nat.card K.1 := by
  change Nat.card ((K.1.comap (orbitProfileProductAction
    (RepeatedOddMarkerPhysicalProfile.multiplicity m g)
    (RepeatedOddMarkerPhysicalProfile.action Ω U))).map
      (RepeatedOddMarkerPhysicalProfile.productEquiv Ω m U g).toMonoidHom) = _
  rw [Subgroup.card_map_of_injective
      (f := (RepeatedOddMarkerPhysicalProfile.productEquiv Ω m U g).toMonoidHom)
      (RepeatedOddMarkerPhysicalProfile.productEquiv Ω m U g).injective,
    card_comap_of_le_range (orbitProfileProductAction_injective _ _)
      (orbitProfileFull_le_product_range K.2)]

/-- The weighted form of `RepeatedOddMarkerPhysicalProfile.card_physical_rat`. -/
theorem marker_physical_orderSum (g : ℕ) {X : Type}
    (e : RepeatedOddMarkerPhysicalProfile.ModelPoints Ω m g ≃ X)
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (hdegree : ∀ a, Fintype.card (Ω a) ≠ 3) (s : ℕ) :
    ∑ᶠ H : RepeatedOddMarkerPhysicalProfile.PhysicalFamily Ω m U g X, (Nat.card H.1 : ℝ) ^ s =
      ((3 * g + ∑ a, m a * Fintype.card (Ω a)).factorial : ℝ) *
        (∑ᶠ H : RepeatedOddMarkerImageSum.Family
          (RepeatedOddMarkerPhysicalProfile.imagePredicate Ω m U g), (Nat.card H.1 : ℝ) ^ s) /
        ((6 : ℝ) ^ g * g.factorial *
          (RepeatedOddMarkerPhysicalProfile.exteriorDenominator Ω m U : ℝ)) := by
  have h := fullOrbitProfileOn_orderSum (RepeatedOddMarkerPhysicalProfile.multiplicity m g)
    (RepeatedOddMarkerPhysicalProfile.action Ω U) e
    (RepeatedOddMarkerPhysicalProfile.action_transitive Ω U htrans)
    (RepeatedOddMarkerPhysicalProfile.action_separated Ω U hsep hdegree) s
  have hden := congrArg (fun x : ℚ => (x : ℝ))
    (RepeatedOddMarkerPhysicalProfile.originalDenominator Ω m U g)
  push_cast at hden
  rw [RepeatedOddMarkerPhysicalProfile.physicalDegree Ω m g, hden] at h
  have hmodel := finsum_comp_equiv (RepeatedOddMarkerPhysicalProfile.modelImageEquiv Ω m U g)
    (f := fun H : RepeatedOddMarkerImageSum.Family
      (RepeatedOddMarkerPhysicalProfile.imagePredicate Ω m U g) => (Nat.card H.1 : ℝ) ^ s)
  have hmodel' : ∑ᶠ K : {K : Subgroup (Equiv.Perm
        (RepeatedOddMarkerPhysicalProfile.ModelPoints Ω m g)) //
        OrbitProfileFull (RepeatedOddMarkerPhysicalProfile.action Ω U) 1 K},
        (Nat.card K.1 : ℝ) ^ s =
      ∑ᶠ H : RepeatedOddMarkerImageSum.Family
        (RepeatedOddMarkerPhysicalProfile.imagePredicate Ω m U g), (Nat.card H.1 : ℝ) ^ s := by
    rw [← hmodel]
    exact finsum_congr fun K => by rw [card_modelImage]
  rw [h, hmodel']

end Marker

end SymmetricSubgroupAsymptotics.OrderMoments

end
