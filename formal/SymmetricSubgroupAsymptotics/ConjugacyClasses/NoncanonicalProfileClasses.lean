module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.CanonicalProfileClasses

@[expose] public section

/-!
# Classes of noncanonical full subgroups of one profile

A full model subgroup is noncanonical when its product subgroup does not contain the kernel of
the binary quotient. The profile symmetries preserve the noncanonical full subgroups
(`profileNoncanonicalFull_natural`). A symmetry that fixes one of them fixes its binary image, so
the subgroups it fixes number at most the noncanonical subgroups whose binary image is invariant
under its linear map (`card_fixed_noncanonical_le`). Hence the orbits times the order of the
symmetry group are at most the noncanonical subgroups times the symmetries with identity linear
map, plus these counts for the other symmetries (`profileNoncanonical_orbits_le`).
-/

set_option autoImplicit false
noncomputable section

namespace SymmetricSubgroupAsymptotics

local instance noncanonicalProfileClassesPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

open MulAction

variable {ι : Type*} {Ω : ι → Type*} {m : ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}
  (Q : LocalBinaryQuotients U)

/-- A subgroup in the product range is canonical if its relabelling by a symmetry is. -/
theorem profileCanonical_of_relabel [Finite ι] [∀ i, Finite (Ω i)]
    (c : OrbitProfileCoordinates Ω m U) {K : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m))}
    (hK : K ≤ (orbitProfileProductAction m U).range)
    (hcan : ProfileCanonical Q (relabelSubgroup (orbitProfileCoordinatePerm c) K)) :
    ProfileCanonical Q K := by
  unfold ProfileCanonical at *
  rw [comap_relabel_eq_map c hK, ← ker_map_profileProductConj Q c] at hcan
  exact (Subgroup.map_le_map_iff_of_injective (profileProductConj_injective c)).mp hcan

/-- The noncanonical full subgroups form a natural family. -/
theorem profileNoncanonicalFull_natural [Finite ι] [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] :
    OrbitProfileFamilyNatural Ω m U
      (fun K ↦ OrbitProfileFull U 1 K ∧ ¬ ProfileCanonical Q K) := by
  intro w hw K hK
  obtain ⟨c, rfl⟩ : w ∈ Set.range (@orbitProfileCoordinatePerm ι Ω m U) := hw
  exact ⟨orbitProfileFull_family_natural m U _ (Set.mem_range_self c) K hK.1,
    fun hcan ↦ hK.2 (profileCanonical_of_relabel Q c (orbitProfileFull_le_product_range hK.1)
      hcan)⟩

section Orbits

variable [Fintype ι] [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]

/-- The noncanonical full model subgroups. -/
abbrev ProfileNoncanonicalSubgroups (Q : LocalBinaryQuotients U) :=
  {K : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) //
    OrbitProfileFull U 1 K ∧ ¬ ProfileCanonical Q K}

/-- The noncanonical full model subgroups with a given binary image. -/
abbrev ProfileNoncanonicalWithImage (Q : LocalBinaryQuotients U)
    (V : Submodule (ZMod 2) (ProfileSpace m Q)) :=
  {K : ProfileNoncanonicalSubgroups (m := m) Q //
    profileImage Q (K.1.comap (orbitProfileProductAction m U)) = V}

/-- The profile symmetries acting on the noncanonical full model subgroups. -/
def profileNoncanonicalAction :
    MulAction (orbitProfileSymmetries Ω m U) (ProfileNoncanonicalSubgroups (m := m) Q) :=
  orbitProfileSymmetriesAction (profileNoncanonicalFull_natural Q)

/-- The noncanonical subgroups fixed by one symmetry number at most the noncanonical subgroups
whose binary image is invariant under its linear map. -/
theorem card_fixed_noncanonical_le [Fintype (ProfileNoncanonicalSubgroups (m := m) Q)]
    [DecidableEq (ProfileNoncanonicalSubgroups (m := m) Q)] (w : orbitProfileSymmetries Ω m U) :
    letI := profileNoncanonicalAction (m := m) Q
    (Finset.univ.filter (fun K : ProfileNoncanonicalSubgroups (m := m) Q ↦ w • K = K)).card ≤
      ∑ᶠ V : InvariantSubspaces (profileSymmetryLinear Q w),
        Nat.card (ProfileNoncanonicalWithImage (m := m) Q V.1) := by
  classical
  letI := profileNoncanonicalAction (m := m) Q
  haveI : Fintype (InvariantSubspaces (profileSymmetryLinear Q w)) := Fintype.ofFinite _
  rw [← Nat.card_eq_finsetCard, finsum_eq_sum_of_fintype, ← Nat.card_sigma]
  refine Nat.card_le_card_of_injective
    (fun K ↦ ⟨⟨profileImage Q (K.1.1.comap (orbitProfileProductAction m U)),
      profileImage_invariant_of_fixed Q w (orbitProfileFull_le_product_range K.1.2.1)
        (congrArg Subtype.val (Finset.mem_filter.mp K.2).2)⟩, ⟨K.1, rfl⟩⟩) ?_
  intro K₁ K₂ h
  exact Subtype.ext (congrArg (fun x : (Σ V : InvariantSubspaces (profileSymmetryLinear Q w),
    ProfileNoncanonicalWithImage (m := m) Q V.1) ↦ x.2.1) h)

/-- The orbits of the profile symmetries on the noncanonical full subgroups, times the order of
the symmetry group, are at most the noncanonical subgroups times the symmetries with identity
linear map, plus, for each other symmetry, the noncanonical subgroups whose binary image is
invariant under its linear map. -/
theorem profileNoncanonical_orbits_le :
    letI := profileNoncanonicalAction (m := m) Q
    Nat.card (orbitRel.Quotient (orbitProfileSymmetries Ω m U)
        (ProfileNoncanonicalSubgroups (m := m) Q)) * Nat.card (orbitProfileSymmetries Ω m U) ≤
      Nat.card (ProfileNoncanonicalSubgroups (m := m) Q) *
          Nat.card {w : orbitProfileSymmetries Ω m U // profileSymmetryLinear Q w = LinearMap.id} +
        ∑ᶠ w : {w : orbitProfileSymmetries Ω m U // profileSymmetryLinear Q w ≠ LinearMap.id},
          ∑ᶠ V : InvariantSubspaces (profileSymmetryLinear Q w.1),
            Nat.card (ProfileNoncanonicalWithImage (m := m) Q V.1) := by
  classical
  letI := profileNoncanonicalAction (m := m) Q
  haveI : Fintype (ProfileNoncanonicalSubgroups (m := m) Q) := Fintype.ofFinite _
  haveI : Fintype (orbitProfileSymmetries Ω m U) := Fintype.ofFinite _
  let T : Finset (orbitProfileSymmetries Ω m U) :=
    Finset.univ.filter (fun w ↦ profileSymmetryLinear Q w = LinearMap.id)
  have hT : Nat.card {w : orbitProfileSymmetries Ω m U // profileSymmetryLinear Q w = LinearMap.id} =
      T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hX : Nat.card (ProfileNoncanonicalSubgroups (m := m) Q) =
      (Finset.univ : Finset (ProfileNoncanonicalSubgroups (m := m) Q)).card := by
    rw [Nat.card_eq_fintype_card, Finset.card_univ]
  have hup := card_orbits_mul_le_sum (A := orbitProfileSymmetries Ω m U)
    (X := ProfileNoncanonicalSubgroups (m := m) Q) (fun w K ↦ w • K = K) (fun K w hw ↦ hw)
  refine hup.trans ?_
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun w : orbitProfileSymmetries Ω m U ↦ profileSymmetryLinear Q w = LinearMap.id)]
  gcongr
  · -- The symmetries with identity linear map.
    calc
      _ ≤ ∑ _w ∈ T, (Finset.univ : Finset (ProfileNoncanonicalSubgroups (m := m) Q)).card :=
        Finset.sum_le_sum fun w _ ↦ Finset.card_le_univ _
      _ = _ := by
        rw [Finset.sum_const, smul_eq_mul, hT, hX, mul_comm]
  · -- The other symmetries.
    calc
      _ ≤ ∑ w ∈ Finset.univ.filter
            (fun w : orbitProfileSymmetries Ω m U ↦ ¬ profileSymmetryLinear Q w = LinearMap.id),
          ∑ᶠ V : InvariantSubspaces (profileSymmetryLinear Q w),
            Nat.card (ProfileNoncanonicalWithImage (m := m) Q V.1) :=
        Finset.sum_le_sum fun w _ ↦ card_fixed_noncanonical_le Q w
      _ = _ := Finset.sum_subtype _ (fun w ↦ by simp) _

end Orbits

end SymmetricSubgroupAsymptotics
