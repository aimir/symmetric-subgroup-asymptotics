module

public import SymmetricSubgroupAsymptotics.GroupTheory.CriticalSubgroupStructure
public import SymmetricSubgroupAsymptotics.Counting.OddProfileAssembly
public import SymmetricSubgroupAsymptotics.Counting.CriticalProfileAssembly
public import SymmetricSubgroupAsymptotics.Counting.CriticalCanonicalProfiles
public import SymmetricSubgroupAsymptotics.GroupTheory.WeightedCounting
public import SymmetricSubgroupAsymptotics.GroupTheory.WeightedCriticalAssembly
public import SymmetricSubgroupAsymptotics.GroupTheory.OddCriticalProfiles
public import SymmetricSubgroupAsymptotics.Analysis.GaussianCount
public import SymmetricSubgroupAsymptotics.Analysis.Foundations

@[expose] public section

/-!
# Sectors of the critical family

The critical subgroups of `S_n` are a disjoint union over their orbit profiles. This file
counts the critical subgroups whose profiles lie in a given set: `EvenCriticalSector` and
`OddCriticalSector` are these subfamilies, and `evenCriticalSector_card` and
`oddCriticalSector_card` give their sizes. By
`AssembledOrbitProfilesOn.card_subtype_le`, the critical subgroups with a property lie in such a
subfamily when every profile whose subgroups can have the property lies in it.

It also proves that the orbit of a point of a block of a full orbit profile is the whole block
(`OrbitProfileFullOn.orbit_ncard_eq`), and bounds the model counts uniformly
(`criticalModelSubgroups_le`).
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators Classical
open Filter

namespace SymmetricSubgroupAsymptotics

instance AssembledOrbitProfilesOn.instFinite {τ ι : Type*} {Ω : ι → Type*}
    {m : τ → ι → ℕ}
    {P : ∀ t, Subgroup (Equiv.Perm (OrbitProfilePoints Ω (m t))) → Prop}
    {X : Type*} [Finite X] :
    Finite (AssembledOrbitProfilesOn m P X) :=
  Finite.of_injective
    (fun H : AssembledOrbitProfilesOn m P X ↦
      ((H.1 : Subgroup (Equiv.Perm X)) : Set (Equiv.Perm X)))
    (fun _ _ h ↦ Subtype.ext (SetLike.coe_injective h))

/-- The subgroups of an assembled family with a property `Q` lie in the subfamily indexed by
`f`, if every profile whose subgroups can have `Q` is in the range of `f`. -/
theorem AssembledOrbitProfilesOn.card_subtype_le {τ σ ι : Type*} {Ω : ι → Type*} {n : ℕ}
    {m : τ → ι → ℕ}
    {P : ∀ t, Subgroup (Equiv.Perm (OrbitProfilePoints Ω (m t))) → Prop}
    (f : σ → τ) (Q : Subgroup (Equiv.Perm (Fin n)) → Prop)
    (hQ : ∀ t (e : OrbitProfilePoints Ω (m t) ≃ Fin n) K, P t K → Q (relabelSubgroup e K) →
      ∃ s, f s = t) :
    Nat.card {H : AssembledOrbitProfilesOn m P (Fin n) // Q H.1} ≤
      Nat.card (AssembledOrbitProfilesOn (fun s ↦ m (f s)) (fun s ↦ P (f s)) (Fin n)) := by
  refine Nat.card_le_card_of_injective
    (fun H ↦ (⟨H.1.1, by
      obtain ⟨t, e, K, hK, hKH⟩ := H.1.2
      obtain ⟨s, rfl⟩ := hQ t e K hK (by rw [hKH]; exact H.2)
      exact ⟨s, e, K, hK, hKH⟩⟩ :
        AssembledOrbitProfilesOn (fun s ↦ m (f s)) (fun s ↦ P (f s)) (Fin n)))
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)))

/-- The subgroups with a property `P` number at most those without `Q` plus those with `Q` and
`P`. -/
theorem natCard_subtype_le_add {α : Type*} [Finite α] (P Q : α → Prop) :
    Nat.card {x // P x} ≤ Nat.card {x // ¬ Q x} + Nat.card {x // Q x ∧ P x} := by
  rw [← Nat.card_sum]
  refine Nat.card_le_card_of_injective
    (fun x ↦ if h : Q x.1 then Sum.inr ⟨x.1, h, x.2⟩ else Sum.inl ⟨x.1, h⟩) ?_
  intro a b hab
  dsimp only at hab
  by_cases ha : Q a.1 <;> by_cases hb : Q b.1
  · rw [dif_pos ha, dif_pos hb] at hab
    exact Subtype.ext (Subtype.mk.inj (Sum.inr_injective hab))
  · rw [dif_pos ha, dif_neg hb] at hab
    exact absurd hab Sum.inr_ne_inl
  · rw [dif_neg ha, dif_pos hb] at hab
    exact absurd hab Sum.inl_ne_inr
  · rw [dif_neg ha, dif_neg hb] at hab
    exact Subtype.ext (Subtype.mk.inj (Sum.inl_injective hab))

theorem natCard_eq_add_compl {α : Type*} [Finite α] (Q : α → Prop) :
    Nat.card α = Nat.card {x // Q x} + Nat.card {x // ¬ Q x} := by
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl Q).symm

/-- Every critical subgroup of `S_{2R}` with a property `P` is a member of
`EvenCriticalSubgroups R` with `P`. -/
theorem card_isCriticalSubgroup_even_le (R : ℕ)
    (P : Subgroup (Equiv.Perm (Fin (2 * R))) → Prop) :
    Nat.card {H // IsCriticalSubgroup (2 * R) H ∧ P H} ≤
      Nat.card {J : EvenCriticalSubgroups R // P J.1} := by
  refine Nat.card_le_card_of_injective
    (fun H ↦ (⟨((isCriticalSubgroup_even_iff R H.1).mp H.2.1).choose, by
      rw [((isCriticalSubgroup_even_iff R H.1).mp H.2.1).choose_spec]; exact H.2.2⟩ :
        {J : EvenCriticalSubgroups R // P J.1})) ?_
  intro a b hab
  have h := congrArg (fun J : {J : EvenCriticalSubgroups R // P J.1} ↦ J.1.1) hab
  exact Subtype.ext ((((isCriticalSubgroup_even_iff R a.1).mp a.2.1).choose_spec).symm.trans
    (h.trans ((isCriticalSubgroup_even_iff R b.1).mp b.2.1).choose_spec))

/-- Every critical subgroup of `S_{2R+1}` with a property `P` is a member of
`OddCriticalSubgroups R` with `P`. -/
theorem card_isCriticalSubgroup_odd_le (R : ℕ)
    (P : Subgroup (Equiv.Perm (Fin (2 * R + 1))) → Prop) :
    Nat.card {H // IsCriticalSubgroup (2 * R + 1) H ∧ P H} ≤
      Nat.card {J : OddCriticalSubgroups R // P J.1} := by
  refine Nat.card_le_card_of_injective
    (fun H ↦ (⟨((isCriticalSubgroup_odd_iff R H.1).mp H.2.1).choose, by
      rw [((isCriticalSubgroup_odd_iff R H.1).mp H.2.1).choose_spec]; exact H.2.2⟩ :
        {J : OddCriticalSubgroups R // P J.1})) ?_
  intro a b hab
  have h := congrArg (fun J : {J : OddCriticalSubgroups R // P J.1} ↦ J.1.1) hab
  exact Subtype.ext ((((isCriticalSubgroup_odd_iff R a.1).mp a.2.1).choose_spec).symm.trans
    (h.trans ((isCriticalSubgroup_odd_iff R b.1).mp b.2.1).choose_spec))

/-- The critical subgroups of `S_{2R}` whose profiles are in the range of `f`. -/
abbrev EvenCriticalSector (R : ℕ) {σ : Type*} (f : σ → criticalProfiles R) :=
  AssembledOrbitProfilesOn (fun s ↦ (f s).1.multiplicity)
    (fun s ↦ OrbitProfileFull (m := (f s).1.multiplicity) criticalActionSubgroup 1)
    (Fin (2 * R))

theorem evenCriticalSector_card (R : ℕ) {σ : Type*} [Fintype σ] (f : σ → criticalProfiles R)
    (hf : Function.Injective f) :
    (Nat.card (EvenCriticalSector R f) : ℚ) =
      ((2 * R).factorial : ℚ) *
        ∑ s, (f s).1.weight * Nat.card (CriticalModelSubgroups (f s).1) := by
  have hn (s : σ) :
      ∑ i, (f s).1.multiplicity i * Fintype.card (criticalActionPoints i) = 2 * R := by
    rw [(f s).1.physical_degree, (mem_criticalProfiles R (f s).1).mp (f s).2]
  have hm : Function.Injective (fun s ↦ (f s).1.multiplicity) := by
    intro a b h
    exact hf (Subtype.ext (CriticalProfile.multiplicity_injective h))
  have h := assembledOrbitProfilesOn_fin_card_rat
    (m := fun s ↦ (f s).1.multiplicity)
    (P := fun s ↦ OrbitProfileFull (m := (f s).1.multiplicity) criticalActionSubgroup 1)
    (2 * R) hn hm (fun _ _ h ↦ h)
    (fun s ↦ orbitProfileFull_family_natural (f s).1.multiplicity criticalActionSubgroup)
    criticalAction_transitive criticalAction_types_separated
  rw [h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [div_eq_mul_inv, (f s).1.original_normalizer_weight]
  ring

/-- The critical subgroups of `S_{2R+1}` whose profiles are in the range of `f`. -/
abbrev OddCriticalSector (R : ℕ) {σ : Type*} (f : σ → OddCriticalProfileIndex R) :=
  AssembledOrbitProfilesOn (fun s ↦ oddCriticalIndexMultiplicity R (f s))
    (fun s ↦ OrbitProfileFull (m := oddCriticalIndexMultiplicity R (f s))
      oddCriticalActionSubgroup 1)
    (Fin (2 * R + 1))

theorem oddCriticalSector_card (R : ℕ) {σ : Type*} [Fintype σ]
    (f : σ → OddCriticalProfileIndex R) (hf : Function.Injective f) :
    (Nat.card (OddCriticalSector R f) : ℚ) =
      ((2 * R + 1).factorial : ℚ) * ∑ s,
        ((oddCriticalIndexPair R (f s)).2.weight /
            (if (oddCriticalIndexPair R (f s)).1 then 6 else 1)) *
          Nat.card (OddCriticalModelSubgroups (oddCriticalIndexPair R (f s)).1
            (oddCriticalIndexPair R (f s)).2) := by
  have h := assembledOrbitProfilesOn_fin_card_rat
    (m := fun s ↦ oddCriticalIndexMultiplicity R (f s))
    (P := fun s ↦ OrbitProfileFull (m := oddCriticalIndexMultiplicity R (f s))
      oddCriticalActionSubgroup 1)
    (2 * R + 1) (fun s ↦ oddCriticalIndex_degree R (f s))
    ((oddCriticalIndexMultiplicity_injective R).comp hf) (fun _ _ h ↦ h)
    (fun s ↦ orbitProfileFull_family_natural (oddCriticalIndexMultiplicity R (f s))
      oddCriticalActionSubgroup)
    oddCriticalAction_transitive oddCriticalAction_types_separated
  rw [h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  change _ = _
  rw [div_eq_mul_inv]
  change _ * _ * (∏ i, (Nat.card (Subgroup.normalizer (oddCriticalActionSubgroup i :
    Set (Equiv.Perm (oddCriticalActionPoints i)))) : ℚ) ^
    oddCriticalMultiplicity (oddCriticalIndexPair R (f s)).1 (oddCriticalIndexPair R (f s)).2 i *
      (oddCriticalMultiplicity (oddCriticalIndexPair R (f s)).1
        (oddCriticalIndexPair R (f s)).2 i).factorial)⁻¹ = _
  rw [oddCriticalMultiplicity_weight]
  change ((2 * R + 1).factorial : ℚ) *
    (Nat.card (OddCriticalModelSubgroups (oddCriticalIndexPair R (f s)).1
      (oddCriticalIndexPair R (f s)).2) : ℚ) *
    ((oddCriticalIndexPair R (f s)).2.weight /
      (if (oddCriticalIndexPair R (f s)).1 then 6 else 1)) = _
  ring

/-- The model counts at large rank are at most a constant times the number of subspaces. -/
theorem criticalModelSubgroups_le :
    ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∀ p : CriticalProfile, N ≤ p.rank →
      (Nat.card (CriticalModelSubgroups p) : ℝ) ≤ A * binarySubspaceCount p.rank := by
  obtain ⟨C, hC, N, -, h⟩ := criticalModelSubgroups_relative_error
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    (eventually_rank_mul_exponential_le (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨1 + 2 * C, by linarith, max N L, fun p hp ↦ ?_⟩
  have hG : ((binaryGaussianSum p.rank : ℚ) : ℝ) = (binarySubspaceCount p.rank : ℝ) := by
    exact_mod_cast (binarySubspaceCount_eq_gaussianSum p.rank).symm
  have hpos : (0 : ℝ) < binarySubspaceCount p.rank := by
    exact_mod_cast binarySubspaceCount_pos _
  have h1 := h p (le_trans (le_max_left _ _) hp)
  rw [hG] at h1
  have hlin : (p.rank : ℝ) * (2 : ℝ) ^ (-(p.rank : ℝ) / 2) ≤ 1 := by
    have h2 := hL p.rank (le_trans (le_max_right _ _) hp)
    rw [show -(p.rank : ℝ) / 2 = -(1 / 2) * (p.rank : ℝ) by ring]
    have hr0 : (0 : ℝ) ≤ p.rank := Nat.cast_nonneg _
    exact h2.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  have hexp : (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
  have hsum : C * ((p.rank : ℝ) * (2 : ℝ) ^ (-(p.rank : ℝ) / 2) +
      (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) ≤ 2 * C := by
    nlinarith
  have hq : (Nat.card (CriticalModelSubgroups p) : ℝ) / binarySubspaceCount p.rank ≤
      1 + 2 * C := by
    linarith [(abs_le.mp h1).2]
  rwa [div_le_iff₀ hpos] at hq

/-- The exact benchmark of an even degree. -/
theorem exactBenchmark_two_mul (R : ℕ) :
    exactBenchmark (2 * R) =
      ((2 * R).factorial : ℝ) * binarySubspaceCount R * criticalCoefficient R := by
  have hG : ((binaryGaussianSum R : ℚ) : ℝ) = (binarySubspaceCount R : ℝ) := by
    exact_mod_cast (binarySubspaceCount_eq_gaussianSum R).symm
  have hh : halfDegree (2 * R) = R := by unfold halfDegree; omega
  have hp : parity (2 * R) = 0 := by unfold parity; omega
  rw [exactBenchmark, hh, hG, parityCoefficient, hh, hp]
  simp

/-- The exact benchmark of an odd degree. -/
theorem exactBenchmark_two_mul_add_one (R : ℕ) (hR : 0 < R) :
    exactBenchmark (2 * R + 1) =
      ((2 * R + 1).factorial : ℝ) * binarySubspaceCount R *
        (criticalCoefficient R + criticalCoefficient (R - 1) / 6) := by
  have hG : ((binaryGaussianSum R : ℚ) : ℝ) = (binarySubspaceCount R : ℝ) := by
    exact_mod_cast (binarySubspaceCount_eq_gaussianSum R).symm
  have hh : halfDegree (2 * R + 1) = R := by unfold halfDegree; omega
  have hp : parity (2 * R + 1) = 1 := by unfold parity; omega
  rw [exactBenchmark, hh, hG, parityCoefficient, hh, hp, if_pos ⟨rfl, hR⟩]
  push_cast
  ring

namespace OrbitProfileFullOn

variable {ι X : Type*} {Ω : ι → Type*} {m : ι → ℕ}
  {U : ∀ i, Subgroup (Equiv.Perm (Ω i))} {e : OrbitProfilePoints Ω m ≃ X}
  {H : Subgroup (Equiv.Perm X)}

/-- If each block action is transitive, the orbit of a point is its whole block. -/
theorem orbit_eq_range (hH : OrbitProfileFullOn U e H)
    (htrans : ∀ i (x y : Ω i), ∃ u : U i, (u : Equiv.Perm (Ω i)) x = y)
    (i : ι) (j : Fin (m i)) (x : Ω i) :
    MulAction.orbit H (e ⟨i, j, x⟩) = Set.range (fun y : Ω i => e ⟨i, j, y⟩) := by
  apply (hH.orbit_subset i j x).antisymm
  rintro _ ⟨y, rfl⟩
  obtain ⟨u, hu⟩ := htrans i x y
  obtain ⟨h, hh⟩ := hH.full i j u
  exact ⟨h, (hh x).trans (by rw [hu])⟩

theorem orbit_ncard_eq (hH : OrbitProfileFullOn U e H)
    (htrans : ∀ i (x y : Ω i), ∃ u : U i, (u : Equiv.Perm (Ω i)) x = y)
    (i : ι) (j : Fin (m i)) (x : Ω i) :
    (MulAction.orbit H (e ⟨i, j, x⟩)).ncard = Nat.card (Ω i) := by
  rw [hH.orbit_eq_range htrans, ← Set.image_univ, Set.ncard_image_of_injective, Set.ncard_univ]
  intro a b hab
  have h := e.injective hab
  simpa using h

end OrbitProfileFullOn

end SymmetricSubgroupAsymptotics

end
