module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.S16MixedProfile
public import SymmetricSubgroupAsymptotics.Binary.PermutationFullBlockRankGap
public import SymmetricSubgroupAsymptotics.Binary.BinaryTerminalPermutationRank
public import SymmetricSubgroupAsymptotics.Binary.BinaryMarkedInvariantsCongr
public import SymmetricSubgroupAsymptotics.Binary.BinaryPGroupSubgroupCount
public import SymmetricSubgroupAsymptotics.Counting.IsotropicSubspaces

@[expose] public section

/-!
# Tail families over the S16 tail menu

For a tail profile `m` of half-support `C` over the menu `TailAction`, every full tail subgroup
has the two marks: binary character rank plus one at most `C`, from a full block with the rank gap,
and H² mark at most `C`, for every binary permutation group (`tailFamily_marks`).

A binary subgroup of `S_d`, `d = 4, 8, 16`, has order at most `2^{d-1}`, because `d!` has 2-part
`2^{d-1}`. So the tail product has order `2^u` with `u ≤ 2C`, and the full tail subgroups number at
most `(2C + 1) φ⁻¹ 2^{C²}` (`tailFamily_card_le`). The tail profiles of half-support `C` number at
most `(2C + 1)^{|TailAction|}` (`card_tailProfiles_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.S16TailFamilies

open S16TailMenu S16MixedProfile BinaryCarrierWord BinaryCarrierOccurrenceWord

/-! ### Orders of the tail actions -/

theorem one_le_degree (w : TailWidth) : 1 ≤ w.degree := by
  cases w <;> decide

/-- A binary subgroup of `S_d`, `d = 4, 8, 16`, has order at most `2^{d-1}`. -/
theorem card_le_of_isPGroup (w : TailWidth) (U : Subgroup (Equiv.Perm (Fin w.degree)))
    (hU : IsPGroup 2 U) : Nat.card U ≤ 2 ^ (w.degree - 1) := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hU
  have hdvd : 2 ^ k ∣ (w.degree).factorial := by
    have h := Subgroup.card_subgroup_dvd_card U
    rwa [hk, Nat.card_perm, Nat.card_fin] at h
  rw [hk]
  apply Nat.pow_le_pow_right (by norm_num)
  by_contra hlt
  replace hlt := not_le.mp hlt
  have h1 := one_le_degree w
  have hd : 2 ^ w.degree ∣ (w.degree).factorial :=
    (Nat.pow_dvd_pow 2 (by omega : w.degree ≤ k)).trans hdvd
  revert hd
  cases w <;> decide

/-! ### The tail families -/

variable (m : TailAction → ℕ) {L : ℕ} (e : Fin L ≃ Σ i, Fin (m i))

/-- The local factors of the tail menu. -/
abbrev tailFactor : TailAction → Factor :=
  BinaryCarrierMixedProfile.localFactor tailPoints tailActionSubgroup tailAction_binary

/-- The word of local factors of a tail profile. -/
abbrev tailWord : List Factor := occurrenceWord tailFactor m e

theorem card_tailPoints :
    Nat.card (OrbitProfilePoints tailPoints m) = ∑ i, m i * i.1.degree := by
  rw [Nat.card_eq_fintype_card]
  simp only [OrbitProfilePoints, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]

/-- Both marks hold for every full tail subgroup of a nonempty tail profile. -/
theorem tailFamily_marks (C : ℕ) (hC : ∑ i, m i * i.1.degree = 2 * C) (hpos : 1 ≤ C)
    (H : Family (tailWord m e)) :
    binaryCharacterRank H.1 + 1 ≤ C ∧
      Module.finrank (ZMod 2) (terminalRestrictedInflationKernel H.1) ≤ C := by
  let K : Subgroup (OrbitProfileProductGroup m tailActionSubgroup) :=
    H.1.map (occurrenceEquiv tailFactor m e).toMonoidHom
  have hK : OrbitProfileProductFull m tailActionSubgroup K :=
    fun i j u ↦ (occurrenceFull_map_iff tailFactor m e H.1).mpr H.2 i j u
  let ρ := orbitProfileProductAction m tailActionSubgroup
  let J := K.map ρ
  let e₁ : H.1 ≃* K := H.1.equivMapOfInjective _ (occurrenceEquiv tailFactor m e).injective
  let e₂ : K ≃* J :=
    K.equivMapOfInjective ρ (orbitProfileProductAction_injective m tailActionSubgroup)
  have hJ : IsPGroup 2 J :=
    ((product_binary (tailWord m e)).to_subgroup H.1).of_equiv (e₁.trans e₂)
  have hfull : OrbitProfileFullOn tailActionSubgroup (Equiv.refl _) J :=
    (orbitProfileFullOn_iff tailActionSubgroup 1 J).mpr (orbitProfileProductFull_map hK)
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, m i * i.1.degree ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by omega)
  have hmi : 0 < m i := Nat.pos_of_ne_zero fun h ↦ hi (by simp [h])
  have hrank := (hfull.fullBlock i ⟨0, hmi⟩).rank_add_one_le_half hJ (tailAction_rankGap i)
  have hτ := terminalRestrictedInflationKernel_literal_permutation_le_half J hJ
  have h2 : 2 * C / 2 = C := by omega
  rw [card_tailPoints, hC, h2] at hrank hτ
  refine ⟨?_, ?_⟩
  · rw [binaryCharacterRank_congr (e₁.trans e₂)]
    exact hrank
  · rw [terminalRestrictedInflationKernel_finrank_congr (e₁.trans e₂)]
    exact hτ

/-- The tail product has order `2^u` with `u` at most the number of tail points. -/
theorem card_tailProduct :
    ∃ u : ℕ, Nat.card (Product (tailWord m e)) = 2 ^ u ∧ u ≤ ∑ i, m i * i.1.degree := by
  obtain ⟨u, hu⟩ := IsPGroup.iff_card.mp (product_binary (tailWord m e))
  refine ⟨u, hu, ?_⟩
  have hcard : Nat.card (Product (tailWord m e)) =
      ∏ i, Nat.card (tailActionSubgroup i) ^ m i := by
    rw [Nat.card_congr (occurrenceEquiv tailFactor m e).toEquiv]
    simp only [OccurrenceProduct, Nat.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rfl
  have hle : ∏ i, Nat.card (tailActionSubgroup i) ^ m i ≤ 2 ^ ∑ i, m i * i.1.degree := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod fun i _ ↦ ?_
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left ((card_le_of_isPGroup i.1 i.2.1 i.2.2.1).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))) _
  rw [hcard] at hu
  rw [hu] at hle
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hle

/-- The full tail subgroups of half-support `C` number at most `(2C + 1) φ⁻¹ 2^{C²}`. -/
theorem tailFamily_card_le (C : ℕ) (hC : ∑ i, m i * i.1.degree = 2 * C) :
    (Nat.card (Family (tailWord m e)) : ℝ) ≤
      (2 * C + 1) * eulerProduct⁻¹ * (2 : ℝ) ^ ((C : ℝ) ^ 2) := by
  obtain ⟨u, hu, hle⟩ := card_tailProduct m e
  rw [hC] at hle
  have h1 := BinaryPGroupSubgroupCount.onto_subfamily_card_le_binarySubspaceCount
    (MonoidHom.id (Product (tailWord m e))) Function.surjective_id u hu (Full (tailWord m e))
  have h2 := binarySubspaceCount_le_rpow u
  have hu' : (u : ℝ) ≤ 2 * C := by exact_mod_cast hle
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have he : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr euler_positive.le
  have hA : (u : ℝ) + 1 ≤ 2 * C + 1 := by linarith
  have hB : (2 : ℝ) ^ ((u : ℝ) ^ 2 / 4) ≤ (2 : ℝ) ^ ((C : ℝ) ^ 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  calc (Nat.card (Family (tailWord m e)) : ℝ) ≤ binarySubspaceCount u := by exact_mod_cast h1
    _ ≤ ((u : ℝ) + 1) * eulerProduct⁻¹ * (2 : ℝ) ^ ((u : ℝ) ^ 2 / 4) := h2
    _ ≤ (2 * C + 1) * eulerProduct⁻¹ * (2 : ℝ) ^ ((u : ℝ) ^ 2 / 4) := by gcongr
    _ ≤ (2 * C + 1) * eulerProduct⁻¹ * (2 : ℝ) ^ ((C : ℝ) ^ 2) := by gcongr

/-! ### Tail profiles -/

/-- The tail profiles of half-support `C`. -/
def tailProfiles (C : ℕ) : Finset (TailAction → ℕ) :=
  (Finset.univ.image fun f : TailAction → Fin (2 * C + 1) ↦ fun i ↦ (f i : ℕ)).filter
    fun m ↦ ∑ i, m i * i.1.degree = 2 * C

omit m in
theorem mem_tailProfiles {C : ℕ} {m : TailAction → ℕ} :
    m ∈ tailProfiles C ↔ ∑ i, m i * i.1.degree = 2 * C := by
  unfold tailProfiles
  rw [Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [Finset.mem_image]
  refine ⟨fun i ↦ ⟨m i, ?_⟩, Finset.mem_univ _, rfl⟩
  have hi : m i * i.1.degree ≤ 2 * C :=
    h ▸ Finset.single_le_sum (fun j _ ↦ Nat.zero_le (m j * j.1.degree)) (Finset.mem_univ i)
  have hm : m i ≤ m i * i.1.degree := Nat.le_mul_of_pos_right _ (one_le_degree i.1)
  omega

theorem card_tailProfiles_le (C : ℕ) :
    (tailProfiles C).card ≤ (2 * C + 1) ^ Fintype.card TailAction := by
  unfold tailProfiles
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

end SymmetricSubgroupAsymptotics.S16TailFamilies
