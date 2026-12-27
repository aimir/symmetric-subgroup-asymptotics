module

public import SymmetricSubgroupAsymptotics.GroupTheory.InvariantTransfer

@[expose] public section

/-!
# Order-weighted sums over families of subgroups

The counting steps of the subgroup proof are injections, surjections, sigma types, and
the orbit-profile count. This file proves their forms for sums of nonnegative weights,
and the orbit-profile count with each subgroup `H` weighted by `|H|^s`
(`fullOrbitProfileOn_orderSum`). The latter groups subgroups by order, as in
`assembledOrbitProfilesOn_fin_invariantSum`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-- An injection that does not decrease the weights. -/
theorem finsum_le_of_injective {A B : Type*} [Finite B] {f : A → B}
    (hf : Function.Injective f) {v : A → ℝ} {w : B → ℝ} (hw : ∀ b, 0 ≤ w b)
    (hvw : ∀ a, v a ≤ w (f a)) : ∑ᶠ a, v a ≤ ∑ᶠ b, w b := by
  haveI : Finite A := Finite.of_injective f hf
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  calc
    ∑ a, v a ≤ ∑ a, w (f a) := Finset.sum_le_sum fun a _ => hvw a
    _ = ∑ b ∈ Finset.univ.image f, w b :=
      (Finset.sum_image (fun x _ y _ h => hf h)).symm
    _ ≤ ∑ b, w b := Finset.sum_le_univ_sum_of_nonneg hw

/-- A surjection whose fibres are weighted at least as much as their image. -/
theorem finsum_le_of_surjective {A B : Type*} [Finite A] {f : A → B}
    (hf : Function.Surjective f) {v : B → ℝ} {w : A → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hvw : ∀ a, v (f a) ≤ w a) : ∑ᶠ b, v b ≤ ∑ᶠ a, w a :=
  finsum_le_of_injective (Function.injective_surjInv hf) hw fun b => by
    have h := hvw (Function.surjInv hf b)
    rwa [Function.surjInv_eq hf] at h

theorem finsum_sigma_eq {A : Type*} {B : A → Type*} [Finite A] [∀ a, Finite (B a)]
    (w : (Σ a, B a) → ℝ) : ∑ᶠ z, w z = ∑ᶠ a, ∑ᶠ b, w ⟨a, b⟩ := by
  letI := Fintype.ofFinite A
  letI : ∀ a, Fintype (B a) := fun a => Fintype.ofFinite (B a)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [finsum_eq_sum_of_fintype]

theorem finsum_sum_eq {A B : Type*} [Finite A] [Finite B] (w : A ⊕ B → ℝ) :
    ∑ᶠ z, w z = ∑ᶠ a, w (.inl a) + ∑ᶠ b, w (.inr b) := by
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Fintype.sum_sum_type]

theorem finsum_le_finsum_of_le {A : Type*} [Finite A] {v w : A → ℝ} (h : ∀ a, v a ≤ w a) :
    ∑ᶠ a, v a ≤ ∑ᶠ a, w a := by
  letI := Fintype.ofFinite A
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun a _ => h a

/-- The order weight `|G|^s`. It is an isomorphism invariant. -/
def orderWeight (s : ℕ) : ∀ (G : Type) [Group G], ℝ := fun G _ => (Nat.card G : ℝ) ^ s

theorem orderWeight_isGroupInvariant (s : ℕ) : IsGroupInvariant (orderWeight s) := by
  intro G H _ _ e
  unfold orderWeight
  rw [Nat.card_congr e.toEquiv]

/-- Relabelling the points does not change the order. -/
theorem card_relabelSubgroup {X Y : Type} (e : X ≃ Y) (K : Subgroup (Equiv.Perm X)) :
    Nat.card (relabelSubgroup e K) = Nat.card K :=
  (Nat.card_congr (e.permCongrHom.subgroupMap K).toEquiv).symm

/-- The subgroups of one assembled family with a given value of `f` are the assembled
family of the model subgroups with that value. -/
def assembledInvariantFiberEquivOn {ι X : Type} {Ω : ι → Type} {m : ι → ℕ}
    (P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop)
    {f : ∀ (G : Type) [Group G], ℝ} (hf : IsGroupInvariant f) (v : ℝ) :
    {H : AssembledOrbitProfileOn P X // f H.1 = v} ≃
      AssembledOrbitProfileOn (fun K ↦ P K ∧ f K = v) X where
  toFun H := ⟨H.1.1, by
    obtain ⟨e, K, hK, hKH⟩ := H.1.2
    exact ⟨e, K, ⟨hK, by rw [← hf.relabel e K, hKH]; exact H.2⟩, hKH⟩⟩
  invFun H := ⟨⟨H.1, by
    obtain ⟨e, K, hK, hKH⟩ := H.2
    exact ⟨e, K, hK.1, hKH⟩⟩, by
    obtain ⟨e, K, hK, hKH⟩ := H.2
    change f H.1 = v
    rw [← hKH, hf.relabel]
    exact hK.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The orbit-profile count with each subgroup weighted by an isomorphism invariant. -/
theorem assembledOrbitProfileOn_invariantSum {ι X : Type} [Fintype ι] {Ω : ι → Type}
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] {m : ι → ℕ}
    {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}
    {P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop}
    (e : OrbitProfilePoints Ω m ≃ X)
    (hfull : ∀ K, P K → OrbitProfileFull U 1 K)
    (hnatural : OrbitProfileFamilyNatural Ω m U P)
    (htrans : ∀ i (x y : Ω i), ∃ u : U i, (u : Equiv.Perm (Ω i)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U) {f : ∀ (G : Type) [Group G], ℝ}
    (hf : IsGroupInvariant f) :
    ∑ᶠ H : AssembledOrbitProfileOn P X, f H.1 =
      ((∑ i, m i * Fintype.card (Ω i)).factorial : ℝ) * (∑ᶠ K : {K // P K}, f K.1) /
        (∏ i, (Nat.card (Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i)))) : ℝ) ^ m i *
          (m i).factorial) := by
  haveI : Finite X := Finite.of_equiv _ e
  haveI : Finite (AssembledOrbitProfileOn P X) :=
    Finite.of_injective (fun H : AssembledOrbitProfileOn P X => H.1) Subtype.val_injective
  obtain ⟨S, hS1, hS2⟩ : ∃ S : Finset ℝ, (∀ H : Subgroup (Equiv.Perm X), f H ∈ S) ∧
      ∀ K : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)), f K ∈ S := by
    have h1 : (Set.range (fun H : Subgroup (Equiv.Perm X) ↦ f H)).Finite :=
      Set.finite_range _
    have h2 : (Set.range (fun K : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) ↦
        f K)).Finite := Set.finite_range _
    refine ⟨(h1.union h2).toFinset, fun H ↦ ?_, fun K ↦ ?_⟩
    · rw [Set.Finite.mem_toFinset]
      exact Or.inl ⟨H, rfl⟩
    · rw [Set.Finite.mem_toFinset]
      exact Or.inr ⟨K, rfl⟩
  let D : ℝ := ∏ i, (Nat.card (Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i)))) : ℝ) ^ m i *
    (m i).factorial
  have hfib : ∀ v, (Nat.card {H : AssembledOrbitProfileOn P X // f H.1 = v} : ℝ) =
      ((∑ i, m i * Fintype.card (Ω i)).factorial : ℝ) * Nat.card {K // P K ∧ f K = v} / D := by
    intro v
    rw [Nat.card_congr (assembledInvariantFiberEquivOn P hf v)]
    have h := assembledOrbitProfileOn_card_rat (P := fun K ↦ P K ∧ f K = v)
      e (fun K hK ↦ hfull K hK.1) (hnatural.and_invariant hf v) htrans hsep
    have h' := congrArg (fun x : ℚ ↦ (x : ℝ)) h
    push_cast at h'
    rw [h']
  have hmod : ∑ᶠ K : {K // P K}, f K.1 = ∑ v ∈ S, v * Nat.card {K // P K ∧ f K = v} := by
    rw [finsum_eq_sum_value (fun K : {K // P K} ↦ f K.1) S (fun K ↦ hS2 K.1)]
    apply Finset.sum_congr rfl
    intro v _
    rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P (fun K ↦ f K = v))]
  rw [finsum_eq_sum_value (fun H : AssembledOrbitProfileOn P X ↦ f H.1) S (fun H ↦ hS1 H.1)]
  simp_rw [hfib, hmod]
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- The orbit-profile count of all full subgroups, each weighted by `|H|^s`. -/
theorem fullOrbitProfileOn_orderSum {ι X : Type} [Fintype ι] {Ω : ι → Type}
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] (m : ι → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Ω i))) (e : OrbitProfilePoints Ω m ≃ X)
    (htrans : ∀ i (x y : Ω i), ∃ u : U i, (u : Equiv.Perm (Ω i)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U) (s : ℕ) :
    ∑ᶠ H : FullOrbitProfileOn Ω m U X, (Nat.card H.1 : ℝ) ^ s =
      ((∑ i, m i * Fintype.card (Ω i)).factorial : ℝ) *
        (∑ᶠ K : {K // OrbitProfileFull (m := m) U 1 K}, (Nat.card K.1 : ℝ) ^ s) /
        (∏ i, (Nat.card (Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i)))) : ℝ) ^ m i *
          (m i).factorial) := by
  have h := assembledOrbitProfileOn_invariantSum (X := X) (P := OrbitProfileFull (m := m) U 1)
    e (fun _ h ↦ h) (orbitProfileFull_family_natural m U) htrans hsep
    (orderWeight_isGroupInvariant s)
  rw [← finsum_comp_equiv (assembledFullOrbitProfileEquiv (X := X) U)]
  exact h

end SymmetricSubgroupAsymptotics.OrderMoments

end
