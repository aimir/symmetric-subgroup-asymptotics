module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ProfileSymmetryAction
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.OrbitCounting
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.InvariantSubspaceFibres
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

/-!
# Classes of canonical full subgroups of a profile

A full model subgroup is canonical when its product subgroup contains the kernel of the binary
quotient. Canonical subgroups are determined by their images in the binary quotient space
(`eq_of_profileImage_eq`), the profile symmetries preserve them (`profileCanonicalFull_natural`),
and a symmetry whose block-monomial map is the identity fixes every one of them
(`relabel_eq_self_of_profileLinear_eq`). A symmetry that fixes a canonical subgroup fixes its
image (`profileImage_invariant_of_fixed`).

So the orbits of the profile symmetries on the canonical subgroups, times the order of the
symmetry group, lie between `|Can| |T|` and `|Can| |T| + ∑_{w ∉ T} I(ρ w)`, where `T` is the set of
symmetries with identity linear map and `I(ρ w)` counts the subspaces invariant under the linear
map of `w` (`profileCanonical_orbits_bounds`).
-/

set_option autoImplicit false
noncomputable section

namespace SymmetricSubgroupAsymptotics

local instance canonicalProfileClassesPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

open MulAction

variable {ι : Type*} {Ω : ι → Type*} {m : ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}
  (Q : LocalBinaryQuotients U)

/-- A model subgroup is canonical when its product subgroup contains the kernel of the binary
quotient. -/
def ProfileCanonical (K : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m))) : Prop :=
  (profileQuotient (m := m) Q).ker ≤ K.comap (orbitProfileProductAction m U)

theorem profileQuotient_conj_eq_one_of (c : OrbitProfileCoordinates Ω m U)
    {y : OrbitProfileProductGroup m U} (hy : profileQuotient Q y = 1) :
    profileQuotient Q (profileProductConj c y) = 1 := by
  have h := profileQuotient_conj Q c y
  rw [hy, toAdd_one, map_zero] at h
  exact Multiplicative.toAdd.injective (h.trans toAdd_one.symm)

/-- The automorphism of a symmetry maps the kernel of the binary quotient onto itself. -/
theorem ker_map_profileProductConj [Finite ι] [∀ i, Finite (Ω i)]
    (c : OrbitProfileCoordinates Ω m U) :
    (profileQuotient (m := m) Q).ker.map (profileProductConj c) = (profileQuotient Q).ker := by
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨y, hy, rfl⟩
    exact profileQuotient_conj_eq_one_of Q c hy
  · rw [Subgroup.card_map_of_injective (profileProductConj_injective c)]

theorem profileCanonical_relabel [Finite ι] [∀ i, Finite (Ω i)]
    (c : OrbitProfileCoordinates Ω m U) {K : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m))}
    (hK : K ≤ (orbitProfileProductAction m U).range) (hcan : ProfileCanonical Q K) :
    ProfileCanonical Q (relabelSubgroup (orbitProfileCoordinatePerm c) K) := by
  unfold ProfileCanonical at *
  rw [comap_relabel_eq_map c hK, ← ker_map_profileProductConj Q c]
  exact Subgroup.map_mono hcan

/-- The canonical full subgroups form a natural family. -/
theorem profileCanonicalFull_natural [Finite ι] [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] :
    OrbitProfileFamilyNatural Ω m U (fun K ↦ OrbitProfileFull U 1 K ∧ ProfileCanonical Q K) := by
  intro w hw K hK
  obtain ⟨c, rfl⟩ : w ∈ Set.range (@orbitProfileCoordinatePerm ι Ω m U) := hw
  exact ⟨orbitProfileFull_family_natural m U _ (Set.mem_range_self c) K hK.1,
    profileCanonical_relabel Q c (orbitProfileFull_le_product_range hK.1) hK.2⟩

/-- A symmetry with identity linear map fixes every canonical full subgroup. -/
theorem relabel_eq_self_of_profileLinear_eq [Finite ι] [∀ i, Finite (Ω i)]
    [∀ i, Nonempty (Ω i)] (c : OrbitProfileCoordinates Ω m U)
    (hc : profileLinear Q c = LinearMap.id) {K : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m))}
    (hfull : OrbitProfileFull U 1 K) (hcan : ProfileCanonical Q K) :
    relabelSubgroup (orbitProfileCoordinatePerm c) K = K := by
  set θ := orbitProfileProductAction m U
  have hK := orbitProfileFull_le_product_range hfull
  have hK' := orbitProfileFull_le_product_range
    (orbitProfileFull_family_natural m U _ (Set.mem_range_self c) K hfull)
  have hmap : (K.comap θ).map (profileProductConj c) = K.comap θ := by
    apply Subgroup.eq_of_le_of_card_ge
    · rintro _ ⟨y, hy, rfl⟩
      have h := profileQuotient_conj Q c y
      rw [hc, LinearMap.id_apply] at h
      have hk : profileProductConj c y * y⁻¹ ∈ (profileQuotient Q).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
        exact Multiplicative.toAdd.injective h
      have := (K.comap θ).mul_mem (hcan hk) hy
      simpa using this
    · rw [Subgroup.card_map_of_injective (profileProductConj_injective c)]
  have hcomap : (relabelSubgroup (orbitProfileCoordinatePerm c) K).comap θ = K.comap θ := by
    rw [comap_relabel_eq_map c hK, hmap]
  rw [← Subgroup.map_comap_eq_self hK', hcomap, Subgroup.map_comap_eq_self hK]

/-- A canonical subgroup consists of the elements whose image lies in its binary image. -/
theorem mem_comap_iff_profileImage {K : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m))}
    (hcan : ProfileCanonical Q K) (y : OrbitProfileProductGroup m U) :
    y ∈ K.comap (orbitProfileProductAction m U) ↔
      Multiplicative.toAdd (profileQuotient Q y) ∈
        profileImage Q (K.comap (orbitProfileProductAction m U)) := by
  rw [mem_profileImage]
  constructor
  · intro hy
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y', hy', he⟩
    have hk : y'⁻¹ * y ∈ (profileQuotient Q).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
      exact Multiplicative.toAdd.injective he
    have := (K.comap (orbitProfileProductAction m U)).mul_mem hy' (hcan hk)
    simpa using this

/-- Canonical subgroups in the product range are determined by their binary images. -/
theorem eq_of_profileImage_eq {K₁ K₂ : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m))}
    (h₁ : K₁ ≤ (orbitProfileProductAction m U).range)
    (h₂ : K₂ ≤ (orbitProfileProductAction m U).range)
    (c₁ : ProfileCanonical Q K₁) (c₂ : ProfileCanonical Q K₂)
    (h : profileImage Q (K₁.comap (orbitProfileProductAction m U)) =
      profileImage Q (K₂.comap (orbitProfileProductAction m U))) : K₁ = K₂ := by
  have hc : K₁.comap (orbitProfileProductAction m U) = K₂.comap (orbitProfileProductAction m U) := by
    ext y
    rw [mem_comap_iff_profileImage Q c₁, mem_comap_iff_profileImage Q c₂, h]
  rw [← Subgroup.map_comap_eq_self h₁, hc, Subgroup.map_comap_eq_self h₂]

section Orbits

variable [Fintype ι] [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]

/-- The canonical full model subgroups. -/
abbrev ProfileCanonicalSubgroups (Q : LocalBinaryQuotients U) :=
  {K : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) //
    OrbitProfileFull U 1 K ∧ ProfileCanonical Q K}

/-- The profile symmetries acting on the canonical full model subgroups. -/
def profileCanonicalAction :
    MulAction (orbitProfileSymmetries Ω m U) (ProfileCanonicalSubgroups (m := m) Q) :=
  orbitProfileSymmetriesAction (profileCanonicalFull_natural Q)

/-- The linear map of the binary quotient induced by a profile symmetry. -/
def profileSymmetryLinear (w : orbitProfileSymmetries Ω m U) :
    ProfileSpace m Q →ₗ[ZMod 2] ProfileSpace m Q :=
  profileLinear Q ((orbitProfileSymmetriesEquiv Ω m U).symm w)

theorem coordinatePerm_symm (w : orbitProfileSymmetries Ω m U) :
    orbitProfileCoordinatePerm ((orbitProfileSymmetriesEquiv Ω m U).symm w) =
      (w : Equiv.Perm (OrbitProfilePoints Ω m)) :=
  congrArg Subtype.val ((orbitProfileSymmetriesEquiv Ω m U).apply_symm_apply w)

/-- A symmetry fixing a canonical subgroup fixes its binary image. -/
theorem profileImage_invariant_of_fixed (w : orbitProfileSymmetries Ω m U)
    {K : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m))}
    (hK : K ≤ (orbitProfileProductAction m U).range)
    (hfix : relabelSubgroup (w : Equiv.Perm (OrbitProfilePoints Ω m)) K = K) :
    profileImage Q (K.comap (orbitProfileProductAction m U)) ≤
      (profileImage Q (K.comap (orbitProfileProductAction m U))).comap
        (profileSymmetryLinear Q w) := by
  rw [← coordinatePerm_symm w] at hfix
  have himg : (profileImage Q (K.comap (orbitProfileProductAction m U))).map
      (profileSymmetryLinear Q w) = profileImage Q (K.comap (orbitProfileProductAction m U)) := by
    rw [profileSymmetryLinear, ← profileImage_map_conj, ← comap_relabel_eq_map _ hK, hfix]
  exact Submodule.map_le_iff_le_comap.mp himg.le

/-- The canonical subgroups fixed by one symmetry number at most the invariant subspaces of
its linear map. -/
theorem card_fixed_le_invariantSubspaces [Fintype (ProfileCanonicalSubgroups (m := m) Q)]
    [DecidableEq (ProfileCanonicalSubgroups (m := m) Q)] (w : orbitProfileSymmetries Ω m U) :
    letI := profileCanonicalAction (m := m) Q
    (Finset.univ.filter (fun K : ProfileCanonicalSubgroups (m := m) Q ↦ w • K = K)).card ≤
      Nat.card (InvariantSubspaces (profileSymmetryLinear Q w)) := by
  letI := profileCanonicalAction (m := m) Q
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective
    (fun K ↦ ⟨profileImage Q (K.1.1.comap (orbitProfileProductAction m U)),
      profileImage_invariant_of_fixed Q w (orbitProfileFull_le_product_range K.1.2.1)
        (congrArg Subtype.val (Finset.mem_filter.mp K.2).2)⟩) ?_
  intro K₁ K₂ h
  apply Subtype.ext
  apply Subtype.ext
  exact eq_of_profileImage_eq Q (orbitProfileFull_le_product_range K₁.1.2.1)
    (orbitProfileFull_le_product_range K₂.1.2.1) K₁.1.2.2 K₂.1.2.2 (congrArg Subtype.val h)

/-- The orbit count of the profile symmetries on the canonical full subgroups lies between
the count of a fixed part and that count plus the invariant subspaces of the other symmetries. -/
theorem profileCanonical_orbits_bounds :
    letI := profileCanonicalAction (m := m) Q
    Nat.card (ProfileCanonicalSubgroups (m := m) Q) *
        Nat.card {w : orbitProfileSymmetries Ω m U // profileSymmetryLinear Q w = LinearMap.id} ≤
      Nat.card (orbitRel.Quotient (orbitProfileSymmetries Ω m U)
        (ProfileCanonicalSubgroups (m := m) Q)) * Nat.card (orbitProfileSymmetries Ω m U) ∧
    Nat.card (orbitRel.Quotient (orbitProfileSymmetries Ω m U)
        (ProfileCanonicalSubgroups (m := m) Q)) * Nat.card (orbitProfileSymmetries Ω m U) ≤
      Nat.card (ProfileCanonicalSubgroups (m := m) Q) *
          Nat.card {w : orbitProfileSymmetries Ω m U // profileSymmetryLinear Q w = LinearMap.id} +
        ∑ᶠ w : {w : orbitProfileSymmetries Ω m U // profileSymmetryLinear Q w ≠ LinearMap.id},
          Nat.card (InvariantSubspaces (profileSymmetryLinear Q w.1)) := by
  classical
  letI := profileCanonicalAction (m := m) Q
  haveI : Fintype (ProfileCanonicalSubgroups (m := m) Q) := Fintype.ofFinite _
  haveI : Fintype (orbitProfileSymmetries Ω m U) := Fintype.ofFinite _
  let T : Finset (orbitProfileSymmetries Ω m U) :=
    Finset.univ.filter (fun w ↦ profileSymmetryLinear Q w = LinearMap.id)
  have hT : Nat.card {w : orbitProfileSymmetries Ω m U // profileSymmetryLinear Q w = LinearMap.id} =
      T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hX : Nat.card (ProfileCanonicalSubgroups (m := m) Q) =
      (Finset.univ : Finset (ProfileCanonicalSubgroups (m := m) Q)).card := by
    rw [Nat.card_eq_fintype_card, Finset.card_univ]
  -- Every element of `T` fixes every canonical subgroup.
  have hfixT : ∀ K : ProfileCanonicalSubgroups (m := m) Q, ∀ w ∈ T, w • K = K := by
    intro K w hw
    have hw' := (Finset.mem_filter.mp hw).2
    apply Subtype.ext
    change relabelSubgroup (w : Equiv.Perm (OrbitProfilePoints Ω m)) K.1 = K.1
    rw [← coordinatePerm_symm w]
    exact relabel_eq_self_of_profileLinear_eq Q _ hw' K.2.1 K.2.2
  refine ⟨?_, ?_⟩
  · rw [hT, hX]
    exact card_mul_le_card_orbits_mul Finset.univ T fun K _ w hw ↦ hfixT K w hw
  · have hup := card_orbits_mul_le_sum (A := orbitProfileSymmetries Ω m U)
      (X := ProfileCanonicalSubgroups (m := m) Q) (fun w K ↦ w • K = K) (fun K w hw ↦ hw)
    refine hup.trans ?_
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun w : orbitProfileSymmetries Ω m U ↦ profileSymmetryLinear Q w = LinearMap.id)]
    gcongr
    · -- The symmetries with identity linear map.
      calc
        _ ≤ ∑ _w ∈ T, (Finset.univ : Finset (ProfileCanonicalSubgroups (m := m) Q)).card :=
          Finset.sum_le_sum fun w _ ↦ Finset.card_le_univ _
        _ = _ := by
          rw [Finset.sum_const, smul_eq_mul, hT, hX, mul_comm]
    · -- The other symmetries.
      calc
        _ ≤ ∑ w ∈ Finset.univ.filter
              (fun w : orbitProfileSymmetries Ω m U ↦ ¬ profileSymmetryLinear Q w = LinearMap.id),
            Nat.card (InvariantSubspaces (profileSymmetryLinear Q w)) :=
          Finset.sum_le_sum fun w _ ↦ card_fixed_le_invariantSubspaces Q w
        _ = _ := Finset.sum_subtype _ (fun w ↦ by simp) _
