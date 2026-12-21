module

public import SymmetricSubgroupAsymptotics.GroupTheory.CriticalSubgroupSectors
public import SymmetricSubgroupAsymptotics.Counting.CriticalModelOrders

@[expose] public section

/-!
# Sums of a function of the order over the critical subgroups

Let `g` be a function of the order. The sum of `g(|H|)` over the critical subgroups `H` of `S_n`
is `n!` times the profile-weighted sum of `g(|K|)` over the model subgroups `K`
(`evenCritical_orderSum`, `oddCritical_orderSum`). This refines the counts of
`evenCriticalSubgroups_card` and `oddCriticalSubgroups_card`, which are the case `g = 1`.

For odd `n`, a model subgroup with an orbit of length 3 contains the alternating group of that
orbit. It has three times the order of the corresponding model subgroup of the profile with one
more orbit of length 2 (`oddS3ModelEquiv_card`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

/-- A sum of a function of a natural number statistic, grouped by the value of the statistic. -/
theorem finsum_comp_eq_sum_card {α : Type*} [Finite α] (φ : α → ℕ) (g : ℕ → ℝ) (S : Finset ℕ)
    (hS : ∀ x, φ x ∈ S) :
    ∑ᶠ x, g (φ x) = ∑ N ∈ S, g N * Nat.card {x // φ x = N} := by
  haveI : Fintype α := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := φ) (fun x _ ↦ hS x)]
  apply Finset.sum_congr rfl
  intro N _
  rw [Finset.sum_congr rfl (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const,
    nsmul_eq_mul, mul_comm]
  congr 1
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

theorem card_relabelSubgroup {X Y : Type*} (e : X ≃ Y) (K : Subgroup (Equiv.Perm X)) :
    Nat.card (relabelSubgroup e K) = Nat.card K :=
  Nat.card_congr (Equiv.subtypeEquiv e.symm.permCongr (fun x ↦ mem_relabelSubgroup e K x))

theorem OrbitProfileFamilyNatural.and_card {ι : Type*} {Ω : ι → Type*} {m : ι → ℕ}
    {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}
    {P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop}
    (h : OrbitProfileFamilyNatural Ω m U P) (N : ℕ) :
    OrbitProfileFamilyNatural Ω m U (fun K ↦ P K ∧ Nat.card K = N) :=
  fun w hw K hK ↦ ⟨h w hw K hK.1, by rw [card_relabelSubgroup]; exact hK.2⟩

/-- The assembled subgroups of a given order are the assembled subgroups of the family of model
subgroups of that order. -/
def assembledOrderFiberEquiv {τ ι X : Type*} {Ω : ι → Type*} (m : τ → ι → ℕ)
    (P : ∀ t, Subgroup (Equiv.Perm (OrbitProfilePoints Ω (m t))) → Prop) (N : ℕ) :
    {H : AssembledOrbitProfilesOn m P X // Nat.card H.1 = N} ≃
      AssembledOrbitProfilesOn m (fun t K ↦ P t K ∧ Nat.card K = N) X where
  toFun H := ⟨H.1.1, by
    obtain ⟨t, e, K, hK, hKH⟩ := H.1.2
    exact ⟨t, e, K, ⟨hK, by rw [← card_relabelSubgroup e K, hKH]; exact H.2⟩, hKH⟩⟩
  invFun H := ⟨⟨H.1, by
    obtain ⟨t, e, K, hK, hKH⟩ := H.2
    exact ⟨t, e, K, hK.1, hKH⟩⟩, by
    obtain ⟨t, e, K, hK, hKH⟩ := H.2
    change Nat.card H.1 = N
    rw [← hKH, card_relabelSubgroup]
    exact hK.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The sum of a function of the order over an assembled family of subgroups of `S_n`. -/
theorem assembledOrbitProfilesOn_fin_orderSum {τ ι : Type*} [Fintype τ] [Fintype ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    {m : τ → ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}
    {P : ∀ t, Subgroup (Equiv.Perm (OrbitProfilePoints Ω (m t))) → Prop}
    (n : ℕ) (hn : ∀ t, ∑ i, m t i * Fintype.card (Ω i) = n)
    (hm : Function.Injective m)
    (hfull : ∀ t K, P t K → OrbitProfileFull U 1 K)
    (hnatural : ∀ t, OrbitProfileFamilyNatural Ω (m t) U (P t))
    (htrans : ∀ i (x y : Ω i), ∃ u : U i, (u : Equiv.Perm (Ω i)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U) (g : ℕ → ℝ) :
    ∑ᶠ H : AssembledOrbitProfilesOn m P (Fin n), g (Nat.card H.1) =
      ∑ t, (n.factorial : ℝ) * (∑ᶠ K : {K // P t K}, g (Nat.card K.1)) /
        (∏ i, (Nat.card (Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i)))) : ℝ) ^ m t i *
          (m t i).factorial) := by
  set S := Finset.range (n.factorial + 1)
  set D : τ → ℝ := fun t ↦
    ∏ i, (Nat.card (Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i)))) : ℝ) ^ m t i *
      (m t i).factorial with hD
  have hpts : ∀ t, Nat.card (OrbitProfilePoints Ω (m t)) = n := by
    intro t
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact hn t
  have hmodel : ∀ t (K : Subgroup (Equiv.Perm (OrbitProfilePoints Ω (m t)))), Nat.card K ∈ S := by
    intro t K
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc Nat.card K ≤ Nat.card (Equiv.Perm (OrbitProfilePoints Ω (m t))) :=
          Subgroup.card_le_card_group K
      _ = n.factorial := by rw [Nat.card_perm, hpts]
  have hlit : ∀ H : Subgroup (Equiv.Perm (Fin n)), Nat.card H ∈ S := by
    intro H
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc Nat.card H ≤ Nat.card (Equiv.Perm (Fin n)) := Subgroup.card_le_card_group H
      _ = n.factorial := by rw [Nat.card_perm, Nat.card_fin]
  have hfib : ∀ N, (Nat.card {H : AssembledOrbitProfilesOn m P (Fin n) // Nat.card H.1 = N} : ℝ) =
      ∑ t, (n.factorial : ℝ) * Nat.card {K // P t K ∧ Nat.card K = N} / D t := by
    intro N
    rw [Nat.card_congr (assembledOrderFiberEquiv m P N)]
    have h := assembledOrbitProfilesOn_fin_card_rat (P := fun t K ↦ P t K ∧ Nat.card K = N)
      n hn hm (fun t K hK ↦ hfull t K hK.1) (fun t ↦ (hnatural t).and_card N) htrans hsep
    have h' := congrArg (fun x : ℚ ↦ (x : ℝ)) h
    push_cast at h'
    rw [h']
  have hmod : ∀ t, ∑ᶠ K : {K // P t K}, g (Nat.card K.1) =
      ∑ N ∈ S, g N * Nat.card {K // P t K ∧ Nat.card K = N} := by
    intro t
    rw [finsum_comp_eq_sum_card (fun K : {K // P t K} ↦ Nat.card K.1) g S (fun K ↦ hmodel t K.1)]
    apply Finset.sum_congr rfl
    intro N _
    rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (P t) (fun K ↦ Nat.card K = N))]
  rw [finsum_comp_eq_sum_card (fun H : AssembledOrbitProfilesOn m P (Fin n) ↦ Nat.card H.1) g S
    (fun H ↦ hlit H.1)]
  simp_rw [hfib, hmod]
  change ∑ N ∈ S, g N * ∑ t, (n.factorial : ℝ) * Nat.card {K // P t K ∧ Nat.card K = N} / D t =
    ∑ t, (n.factorial : ℝ) * (∑ N ∈ S, g N * Nat.card {K // P t K ∧ Nat.card K = N}) / D t
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro N _
  ring

/-- The sum of a function of the order over the critical subgroups of `S_{2R}`. -/
theorem evenCritical_orderSum (R : ℕ) (g : ℕ → ℝ) :
    ∑ᶠ H : EvenCriticalSubgroups R, g (Nat.card H.1) =
      ((2 * R).factorial : ℝ) * ∑ p : criticalProfiles R, (p.1.weight : ℝ) *
        ∑ᶠ K : CriticalModelSubgroups p.1, g (Nat.card K.1) := by
  have hn (p : criticalProfiles R) :
      ∑ i, p.1.multiplicity i * Fintype.card (criticalActionPoints i) = 2 * R := by
    rw [p.1.physical_degree, (mem_criticalProfiles R p.1).mp p.2]
  have hm : Function.Injective (fun p : criticalProfiles R ↦ p.1.multiplicity) := by
    intro p q h
    exact Subtype.ext (CriticalProfile.multiplicity_injective h)
  rw [assembledOrbitProfilesOn_fin_orderSum
    (m := fun p : criticalProfiles R ↦ p.1.multiplicity)
    (P := fun p ↦ OrbitProfileFull (m := p.1.multiplicity) criticalActionSubgroup 1)
    (2 * R) hn hm (fun _ _ h ↦ h)
    (fun p ↦ orbitProfileFull_family_natural p.1.multiplicity criticalActionSubgroup)
    criticalAction_transitive criticalAction_types_separated g, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hw : (∏ i, (Nat.card (Subgroup.normalizer (criticalActionSubgroup i :
      Set (Equiv.Perm (criticalActionPoints i)))) : ℝ) ^ p.1.multiplicity i *
        (p.1.multiplicity i).factorial)⁻¹ = (p.1.weight : ℝ) := by
    have h := congrArg (fun x : ℚ ↦ (x : ℝ)) p.1.original_normalizer_weight
    push_cast at h
    exact h
  rw [div_eq_mul_inv, hw]
  ring

/-! ### The order of the odd model subgroups -/

theorem orbitProfileProductFullEquiv_card {ι : Type*} {Ω : ι → Type*} (m : ι → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Ω i)))
    (H : {H : Subgroup (OrbitProfileProductGroup m U) // OrbitProfileProductFull m U H}) :
    Nat.card (orbitProfileProductFullEquiv m U H).1 = Nat.card H.1 :=
  Subgroup.card_map_of_injective (orbitProfileProductAction_injective m U)

theorem orbitProfileProductFullEquiv_symm_card {ι : Type*} {Ω : ι → Type*} (m : ι → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Ω i)))
    (K : {K : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) // OrbitProfileFull U 1 K}) :
    Nat.card ((orbitProfileProductFullEquiv m U).symm K).1 = Nat.card K.1 := by
  change Nat.card (K.1.comap (orbitProfileProductAction m U)) = _
  conv_rhs => rw [← Subgroup.map_comap_eq_self (orbitProfileFull_le_product_range K.2)]
  rw [Subgroup.card_map_of_injective (orbitProfileProductAction_injective m U)]

theorem oddFullSubgroupEquiv_card {G D : Type*} [Group G] [Group D]
    (e : G ≃* D) (P : Subgroup G → Prop) (Q : Subgroup D → Prop)
    (h : ∀ H, P H ↔ Q (H.map e.toMonoidHom)) (H : {H : Subgroup G // P H}) :
    Nat.card (OddCriticalProfiles.oddFullSubgroupEquiv e P Q h H).1 = Nat.card H.1 :=
  Subgroup.card_map_of_injective e.injective

/-- A full subgroup of `S_3 × D` has three times the order of its image in `C_2 × D`. -/
theorem oddMarkerContractionEquiv_card {D : Type*} [Group D] [Finite D]
    (hfour : ∀ d : D, d ^ 4 = 1) (P : Subgroup D → Prop)
    (H : {H : Subgroup (OddMarkerGroup × D) //
      H.map (MonoidHom.fst OddMarkerGroup D) = ⊤ ∧ P (H.map (MonoidHom.snd OddMarkerGroup D))}) :
    Nat.card H.1 = 3 * Nat.card (oddMarkerContractionEquiv hfour P H).1 := by
  change Nat.card H.1 = 3 * Nat.card (H.1.map oddMarkerContraction)
  have hker := oddMarker_forced_kernel hfour H.1 H.2.1
  have h := card_comap_mul_card (oddMarkerContraction_surjective (D := D))
    (H.1.map oddMarkerContraction)
  rw [Subgroup.comap_map_eq_self hker, Nat.card_prod, Nat.card_prod, oddMarker_group_card,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h
  have hD : 0 < Nat.card D := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 * Nat.card D by omega)
  rw [h]
  ring

theorem oddS3ProductContractionEquiv_card (p : CriticalProfile) (H : OddS3ProductModels p) :
    Nat.card H.1 = 3 * Nat.card (oddS3ProductContractionEquiv p H).1 :=
  oddMarkerContractionEquiv_card (criticalOriginalProduct_pow_four p) _ H

theorem oddBinaryProductModelsEquiv_card (p : CriticalProfile) (H : OddBinaryProductModels p) :
    Nat.card (oddBinaryProductModelsEquiv p H).1 = Nat.card H.1 :=
  Subgroup.card_map_of_injective (criticalAddC2ProductEquiv p).injective

theorem oddSingletonModelEquiv_card (p : CriticalProfile)
    (K : OddCriticalModelSubgroups false p) :
    Nat.card (oddSingletonModelEquiv p K).1 = Nat.card K.1 := by
  simp only [oddSingletonModelEquiv, criticalModelSubgroupsEquivProduct, Equiv.symm_symm,
    Equiv.trans_apply]
  rw [orbitProfileProductFullEquiv_card, oddFullSubgroupEquiv_card,
    orbitProfileProductFullEquiv_symm_card]

/-- A model subgroup with an orbit of length 3 has three times the order of the corresponding
model subgroup of the profile with one more orbit of length 2. -/
theorem oddS3ModelEquiv_card (p : CriticalProfile) (K : OddCriticalModelSubgroups true p) :
    Nat.card K.1 = 3 * Nat.card (oddS3ModelEquiv p K).1 := by
  simp only [oddS3ModelEquiv, oddS3ProductModelsEquivCritical,
    criticalModelSubgroupsEquivProduct, Equiv.symm_symm, Equiv.trans_apply]
  rw [orbitProfileProductFullEquiv_card, oddBinaryProductModelsEquiv_card,
    ← oddS3ProductContractionEquiv_card, oddFullSubgroupEquiv_card,
    orbitProfileProductFullEquiv_symm_card]

theorem oddSingleton_orderSum (p : CriticalProfile) (g : ℕ → ℝ) :
    ∑ᶠ K : OddCriticalModelSubgroups false p, g (Nat.card K.1) =
      ∑ᶠ K : CriticalModelSubgroups p, g (Nat.card K.1) := by
  rw [← finsum_comp_equiv (oddSingletonModelEquiv p)]
  exact finsum_congr (fun K ↦ by rw [oddSingletonModelEquiv_card])

theorem oddS3_orderSum (p : CriticalProfile) (g : ℕ → ℝ) :
    ∑ᶠ K : OddCriticalModelSubgroups true p, g (Nat.card K.1) =
      ∑ᶠ K : CriticalModelSubgroups p.addC2, g (3 * Nat.card K.1) := by
  rw [← finsum_comp_equiv (oddS3ModelEquiv p)]
  exact finsum_congr (fun K ↦ by rw [oddS3ModelEquiv_card])

/-- The sum of a function of the order over the critical subgroups of `S_{2R+1}`, by sector. -/
theorem oddCritical_orderSum_indexed (R : ℕ) (g : ℕ → ℝ) :
    ∑ᶠ H : OddCriticalSubgroups R, g (Nat.card H.1) =
      ∑ q : OddCriticalProfileIndex R, ((2 * R + 1).factorial : ℝ) *
        ((((oddCriticalIndexPair R q).2.weight /
          (if (oddCriticalIndexPair R q).1 then 6 else 1) : ℚ)) : ℝ) *
        ∑ᶠ K : OddCriticalModelSubgroups (oddCriticalIndexPair R q).1
          (oddCriticalIndexPair R q).2, g (Nat.card K.1) := by
  rw [assembledOrbitProfilesOn_fin_orderSum
    (m := oddCriticalIndexMultiplicity R)
    (P := fun q ↦ OrbitProfileFull (m := oddCriticalIndexMultiplicity R q)
      oddCriticalActionSubgroup 1)
    (2 * R + 1) (oddCriticalIndex_degree R) (oddCriticalIndexMultiplicity_injective R)
    (fun _ _ h ↦ h)
    (fun q ↦ orbitProfileFull_family_natural (oddCriticalIndexMultiplicity R q)
      oddCriticalActionSubgroup)
    oddCriticalAction_transitive oddCriticalAction_types_separated g]
  apply Finset.sum_congr rfl
  intro q _
  have hw : (∏ i, (Nat.card (Subgroup.normalizer (oddCriticalActionSubgroup i :
      Set (Equiv.Perm (oddCriticalActionPoints i)))) : ℝ) ^
        oddCriticalMultiplicity (oddCriticalIndexPair R q).1 (oddCriticalIndexPair R q).2 i *
      (oddCriticalMultiplicity (oddCriticalIndexPair R q).1
        (oddCriticalIndexPair R q).2 i).factorial)⁻¹ =
      ((((oddCriticalIndexPair R q).2.weight /
        (if (oddCriticalIndexPair R q).1 then 6 else 1) : ℚ)) : ℝ) := by
    rw [← oddCriticalMultiplicity_weight]
    push_cast
    rfl
  rw [div_eq_mul_inv]
  change _ * _ * (∏ i, (Nat.card (Subgroup.normalizer (oddCriticalActionSubgroup i :
      Set (Equiv.Perm (oddCriticalActionPoints i)))) : ℝ) ^
        oddCriticalMultiplicity (oddCriticalIndexPair R q).1 (oddCriticalIndexPair R q).2 i *
      (oddCriticalMultiplicity (oddCriticalIndexPair R q).1
        (oddCriticalIndexPair R q).2 i).factorial)⁻¹ = _
  rw [hw, mul_right_comm]
  rfl

/-- The sum of a function of the order over the critical subgroups of `S_{2R+1}`. -/
theorem oddCritical_orderSum (R : ℕ) (hR : 0 < R) (g : ℕ → ℝ) :
    ∑ᶠ H : OddCriticalSubgroups R, g (Nat.card H.1) =
      ((2 * R + 1).factorial : ℝ) *
        (∑ p : criticalProfiles R, (p.1.weight : ℝ) *
            ∑ᶠ K : CriticalModelSubgroups p.1, g (Nat.card K.1) +
          (∑ p : criticalProfiles (R - 1), (p.1.weight : ℝ) *
            ∑ᶠ K : CriticalModelSubgroups p.1.addC2, g (3 * Nat.card K.1)) / 6) := by
  rw [oddCritical_orderSum_indexed, Fintype.sum_sum_type]
  simp only [oddCriticalIndexPair, Bool.false_eq_true, ↓reduceIte, div_one]
  rw [mul_add]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [oddSingleton_orderSum]
    ring
  · rw [Finset.sum_div, Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ : criticalProfiles (R - 1) ↦ hR)) _ _
      (fun q ↦ by
        change _ = ((2 * R + 1).factorial : ℝ) * (((q.1.1.weight : ℝ) *
          ∑ᶠ K : CriticalModelSubgroups q.1.1.addC2, g (3 * Nat.card K.1)) / 6)
        rw [oddS3_orderSum]
        push_cast
        ring)

end SymmetricSubgroupAsymptotics

end
