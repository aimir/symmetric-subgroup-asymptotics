module

public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedSums
public import SymmetricSubgroupAsymptotics.Binary.OrbitProfileUpperUnion

@[expose] public section

/-!
# The orbit-profile upper bound with order weights

`assembledOrbitProfilesOn_fin_card_le_real` bounds a finite union of physical orbit-profile
families by the sum of its model counts, with no separation or uniqueness hypothesis. This
file proves the same bound for the sum of a nonnegative isomorphism invariant, such as
`|H|^s` (`assembledOrbitProfilesOn_fin_invariantSum_le`). As in
`assembledOrbitProfilesOn_fin_invariantSum`, the subgroups are grouped by the value of the
invariant, and each fibre is the assembled family of the model subgroups with that value.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-- The weighted form of `assembledOrbitProfilesOn_fin_card_le_real`. -/
theorem assembledOrbitProfilesOn_fin_invariantSum_le {τ ι : Type} [Fintype τ] [Fintype ι]
    {Ω : ι → Type} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    {m : τ → ι → ℕ} (U : ∀ i, Subgroup (Equiv.Perm (Ω i)))
    {P : ∀ t, Subgroup (Equiv.Perm (OrbitProfilePoints Ω (m t))) → Prop}
    (n : ℕ) (hn : ∀ t, ∑ i, m t i * Fintype.card (Ω i) = n)
    (hnatural : ∀ t, OrbitProfileFamilyNatural Ω (m t) U (P t))
    {f : ∀ (G : Type) [Group G], ℝ} (hf : IsGroupInvariant f)
    (hf0 : ∀ (G : Type) [Group G], 0 ≤ f G) :
    ∑ᶠ H : AssembledOrbitProfilesOn m P (Fin n), f H.1 ≤
      ∑ t, (n.factorial : ℝ) * (∑ᶠ K : {K // P t K}, f K.1) /
        (∏ i, (Nat.card (Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i)))) : ℝ) ^ m t i *
          ((m t i).factorial : ℝ)) := by
  obtain ⟨S, hS1, hS2, hS0⟩ : ∃ S : Finset ℝ, (∀ H : Subgroup (Equiv.Perm (Fin n)), f H ∈ S) ∧
      (∀ t (K : Subgroup (Equiv.Perm (OrbitProfilePoints Ω (m t)))), f K ∈ S) ∧
      ∀ v ∈ S, 0 ≤ v := by
    have h1 : (Set.range (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ f H)).Finite :=
      Set.finite_range _
    have h2 : (⋃ t, Set.range (fun K : Subgroup (Equiv.Perm (OrbitProfilePoints Ω (m t))) ↦
        f K)).Finite := Set.finite_iUnion (fun t ↦ Set.finite_range _)
    refine ⟨(h1.union h2).toFinset, fun H ↦ ?_, fun t K ↦ ?_, fun v hv ↦ ?_⟩
    · rw [Set.Finite.mem_toFinset]
      exact Or.inl ⟨H, rfl⟩
    · rw [Set.Finite.mem_toFinset]
      exact Or.inr (Set.mem_iUnion.mpr ⟨t, K, rfl⟩)
    · rw [Set.Finite.mem_toFinset] at hv
      rcases hv with ⟨H, rfl⟩ | hv
      · exact hf0 _
      · obtain ⟨t, K, rfl⟩ := Set.mem_iUnion.mp hv
        exact hf0 _
  set D : τ → ℝ := fun t ↦
    ∏ i, (Nat.card (Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i)))) : ℝ) ^ m t i *
      ((m t i).factorial : ℝ) with hD
  have hfib : ∀ v, (Nat.card {H : AssembledOrbitProfilesOn m P (Fin n) // f H.1 = v} : ℝ) ≤
      ∑ t, (n.factorial : ℝ) * Nat.card {K // P t K ∧ f K = v} / D t := by
    intro v
    rw [Nat.card_congr (assembledInvariantFiberEquiv m P hf v)]
    have h := assembledOrbitProfilesOn_fin_card_le_real m U
      (fun t K ↦ P t K ∧ f K = v) n hn (fun t ↦ (hnatural t).and_invariant hf v)
    apply h.trans_eq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [mul_div_assoc]
  have hmod : ∀ t, ∑ᶠ K : {K // P t K}, f K.1 =
      ∑ v ∈ S, v * Nat.card {K // P t K ∧ f K = v} := by
    intro t
    rw [finsum_eq_sum_value (fun K : {K // P t K} ↦ f K.1) S (fun K ↦ hS2 t K.1)]
    apply Finset.sum_congr rfl
    intro v _
    rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (P t) (fun K ↦ f K = v))]
  rw [finsum_eq_sum_value (fun H : AssembledOrbitProfilesOn m P (Fin n) ↦ f H.1) S
    (fun H ↦ hS1 H.1)]
  calc
    _ ≤ ∑ v ∈ S, v * ∑ t, (n.factorial : ℝ) * Nat.card {K // P t K ∧ f K = v} / D t :=
      Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hfib v) (hS0 v hv)
    _ = ∑ t, (n.factorial : ℝ) * (∑ v ∈ S, v * Nat.card {K // P t K ∧ f K = v}) / D t := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = _ := by simp_rw [hmod, hD]

end SymmetricSubgroupAsymptotics.OrderMoments
