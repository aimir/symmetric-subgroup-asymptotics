module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.NoncanonicalProfileClasses
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.EvenCriticalClasses

@[expose] public section

/-!
# Orbits of a subgroup of the profile symmetries

Two actions have the same number of orbits when a bijection carries every element of one group
to an element of the other with the same effect, and back (`card_orbits_eq_of_equiv`). For model
subgroups this is checked on the product groups: a homomorphism of product groups that
intertwines the automorphisms of two symmetries intertwines their relabellings
(`productModelMap_relabel`).

The symmetries that keep one occurrence of an action in place form a subgroup of index the
number of occurrences of that action (`occurrenceStabilizer_card_mul`). The orbits of a subgroup
`B` of the profile symmetries `A` times `|B|` are at most the orbits of `A` times `|A|`
(`card_orbits_subgroup_relabel_le`). If `B` contains the symmetries with identity linear map,
its orbits on the canonical subgroups satisfy the lower bound of the whole symmetry group with
`|B|` in place of its order (`profileCanonical_subgroup_orbits_lower`).
-/

set_option autoImplicit false
noncomputable section

namespace SymmetricSubgroupAsymptotics

local instance symmetrySubgroupOrbitsPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

open MulAction

/-- Two actions related by a bijection that carries each group element to an element of the
other group with the same effect, and back, have the same number of orbits. -/
theorem card_orbits_eq_of_equiv {A B X Y : Type*} [Group A] [Group B] [MulAction A X]
    [MulAction B Y] (f : X ≃ Y)
    (h₁ : ∀ a : A, ∃ b : B, ∀ x, f (a • x) = b • f x)
    (h₂ : ∀ b : B, ∃ a : A, ∀ x, f (a • x) = b • f x) :
    Nat.card (orbitRel.Quotient A X) = Nat.card (orbitRel.Quotient B Y) := by
  apply Nat.card_congr
  refine Quotient.congr f fun x x' ↦ ?_
  show x ∈ orbit A x' ↔ f x ∈ orbit B (f x')
  rw [mem_orbit_iff, mem_orbit_iff]
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := h₁ a
    exact ⟨b, (hb x').symm⟩
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := h₂ b
    exact ⟨a, f.injective ((ha x').trans hb)⟩

/-- Relabelling the image of a homomorphism by a permutation that conjugates it like an
endomorphism `α` gives the image of the image under `α`. -/
theorem relabelSubgroup_map_of_conj {G X : Type*} [Group G] (θ : G →* Equiv.Perm X)
    (α : G →* G) (σ : Equiv.Perm X) (h : ∀ g, θ (α g) = σ * θ g * σ⁻¹) (H : Subgroup G) :
    relabelSubgroup σ (H.map θ) = (H.map α).map θ := by
  ext x
  have hpc : σ.symm.permCongr x = σ⁻¹ * x * σ := by
    ext y
    simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  rw [mem_relabelSubgroup, hpc, Subgroup.map_map, Subgroup.mem_map, Subgroup.mem_map]
  constructor
  · rintro ⟨g, hg, hgx⟩
    refine ⟨g, hg, ?_⟩
    rw [MonoidHom.comp_apply, h, hgx]
    group
  · rintro ⟨g, hg, hgx⟩
    refine ⟨g, hg, ?_⟩
    rw [MonoidHom.comp_apply, h] at hgx
    rw [← hgx]
    group

section Transport

variable {ι κ : Type*} {Ω : ι → Type*} {Ω' : κ → Type*} {m : ι → ℕ} {m' : κ → ℕ}
  {U : ∀ i, Subgroup (Equiv.Perm (Ω i))} {U' : ∀ i, Subgroup (Equiv.Perm (Ω' i))}

/-- The model subgroup obtained from a model subgroup through a homomorphism of the product
groups. -/
def productModelMap (ψ : OrbitProfileProductGroup m U →* OrbitProfileProductGroup m' U')
    (K : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m))) :
    Subgroup (Equiv.Perm (OrbitProfilePoints Ω' m')) :=
  ((K.comap (orbitProfileProductAction m U)).map ψ).map (orbitProfileProductAction m' U')

/-- A homomorphism of product groups that intertwines the automorphisms of two symmetries
intertwines their relabellings of model subgroups. -/
theorem productModelMap_relabel (c : OrbitProfileCoordinates Ω m U)
    (d : OrbitProfileCoordinates Ω' m' U')
    (ψ : OrbitProfileProductGroup m U →* OrbitProfileProductGroup m' U')
    (hψ : ∀ y, ψ (profileProductConj c y) = profileProductConj d (ψ y))
    {K : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m))}
    (hK : K ≤ (orbitProfileProductAction m U).range) :
    productModelMap ψ (relabelSubgroup (orbitProfileCoordinatePerm c) K) =
      relabelSubgroup (orbitProfileCoordinatePerm d) (productModelMap ψ K) := by
  unfold productModelMap
  rw [comap_relabel_eq_map c hK,
    relabelSubgroup_map_of_conj _ (profileProductConj d) _ (orbitProfileProductAction_conj d)]
  simp only [Subgroup.map_map]
  have h : ψ.comp (profileProductConj c) = (profileProductConj d).comp ψ :=
    MonoidHom.ext fun y ↦ by simp only [MonoidHom.comp_apply, hψ]
  rw [h]

end Transport

section Occurrences

variable {ι : Type*} {Ω : ι → Type*} [Fintype ι] [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
  {m : ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}

theorem orbitProfileSymmetriesEquiv_coe (c : OrbitProfileCoordinates Ω m U) :
    ((orbitProfileSymmetriesEquiv Ω m U c : orbitProfileSymmetries Ω m U) :
      Equiv.Perm (OrbitProfilePoints Ω m)) = orbitProfileCoordinatePerm c :=
  rfl

/-- The coordinates of a symmetry are the coordinates of its permutation. -/
theorem orbitProfileSymmetriesEquiv_symm_eq {w : orbitProfileSymmetries Ω m U}
    {c : OrbitProfileCoordinates Ω m U}
    (h : (w : Equiv.Perm (OrbitProfilePoints Ω m)) = orbitProfileCoordinatePerm c) :
    (orbitProfileSymmetriesEquiv Ω m U).symm w = c :=
  orbitProfileCoordinatePerm_injective ((coordinatePerm_symm w).trans h)

/-- The permutations of the occurrences of the profile symmetries. -/
def occurrencePermHom : orbitProfileSymmetries Ω m U →* ∀ i, Equiv.Perm (Fin (m i)) where
  toFun w := ((orbitProfileSymmetriesEquiv Ω m U).symm w).1
  map_one' := by
    rw [orbitProfileSymmetriesEquiv_symm_eq (c := (fun _ ↦ 1, fun _ _ ↦ 1))]
    · rfl
    · apply Equiv.ext
      rintro ⟨i, j, x⟩
      rfl
  map_mul' w w' := by
    rw [orbitProfileSymmetriesEquiv_symm_eq
      (c := (fun i ↦ ((orbitProfileSymmetriesEquiv Ω m U).symm w).1 i *
          ((orbitProfileSymmetriesEquiv Ω m U).symm w').1 i,
        fun i j ↦ ((orbitProfileSymmetriesEquiv Ω m U).symm w).2 i
            (((orbitProfileSymmetriesEquiv Ω m U).symm w').1 i j) *
          ((orbitProfileSymmetriesEquiv Ω m U).symm w').2 i j))]
    · rfl
    · rw [Subgroup.coe_mul, ← coordinatePerm_symm w, ← coordinatePerm_symm w']
      apply Equiv.ext
      rintro ⟨i, j, x⟩
      rfl

theorem occurrencePermHom_apply (w : orbitProfileSymmetries Ω m U) :
    occurrencePermHom w = ((orbitProfileSymmetriesEquiv Ω m U).symm w).1 := rfl

/-- The profile symmetries that keep the occurrence `j₀` of the action `i₀` in place. -/
def occurrenceStabilizer (i₀ : ι) (j₀ : Fin (m i₀)) : Subgroup (orbitProfileSymmetries Ω m U) :=
  (stabilizer (Equiv.Perm (Fin (m i₀))) j₀).comap
    ((Pi.evalMonoidHom (fun i ↦ Equiv.Perm (Fin (m i))) i₀).comp occurrencePermHom)

theorem mem_occurrenceStabilizer {i₀ : ι} {j₀ : Fin (m i₀)} {w : orbitProfileSymmetries Ω m U} :
    w ∈ occurrenceStabilizer i₀ j₀ ↔ ((orbitProfileSymmetriesEquiv Ω m U).symm w).1 i₀ j₀ = j₀ :=
  Iff.rfl

/-- The stabilizer of an occurrence has index the number of occurrences of its action. -/
theorem occurrenceStabilizer_card_mul [DecidableEq ι]
    (i₀ : ι) (j₀ : Fin (m i₀)) :
    Nat.card (occurrenceStabilizer (Ω := Ω) (U := U) i₀ j₀) * m i₀ =
      Nat.card (orbitProfileSymmetries Ω m U) := by
  rw [← Subgroup.card_mul_index (occurrenceStabilizer (Ω := Ω) (U := U) i₀ j₀)]
  congr 1
  have hsurj : Function.Surjective
      ((Pi.evalMonoidHom (fun i ↦ Equiv.Perm (Fin (m i))) i₀).comp
        (occurrencePermHom (Ω := Ω) (U := U))) := by
    intro σ
    refine ⟨orbitProfileSymmetriesEquiv Ω m U (Pi.mulSingle i₀ σ, fun _ _ ↦ 1), ?_⟩
    show ((orbitProfileSymmetriesEquiv Ω m U).symm
      (orbitProfileSymmetriesEquiv Ω m U (Pi.mulSingle i₀ σ, fun _ _ ↦ 1))).1 i₀ = σ
    rw [Equiv.symm_apply_apply]
    exact Pi.mulSingle_eq_same (M := fun i ↦ Equiv.Perm (Fin (m i))) i₀ σ
  rw [occurrenceStabilizer, Subgroup.index_comap_of_surjective _ hsurj,
    index_stabilizer_of_transitive, Nat.card_eq_fintype_card, Fintype.card_fin]

end Occurrences

section Subgroups

variable {ι : Type*} {Ω : ι → Type*} {m : ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}

/-- A subgroup of the profile symmetries acting on a natural family by relabelling. -/
def subgroupRelabelAction {P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop}
    (B : Subgroup (orbitProfileSymmetries Ω m U)) (hnatural : OrbitProfileFamilyNatural Ω m U P) :
    MulAction B {K // P K} :=
  letI := orbitProfileSymmetriesAction hnatural
  MulAction.compHom _ B.subtype

theorem subgroupRelabelAction_smul_val {P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop}
    (B : Subgroup (orbitProfileSymmetries Ω m U)) (hnatural : OrbitProfileFamilyNatural Ω m U P)
    (w : B) (K : {K // P K}) :
    (@HSMul.hSMul _ _ _ (@instHSMul _ _ (subgroupRelabelAction B hnatural).toSMul) w K).val =
      relabelSubgroup ((w : orbitProfileSymmetries Ω m U) : Equiv.Perm (OrbitProfilePoints Ω m))
        K.val :=
  rfl

section Finite

variable [Finite ι] [∀ i, Finite (Ω i)]

/-- The orbits of a subgroup times its order are the sum of the stabilizer orders. -/
theorem card_orbits_subgroup_relabel_mul {P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop}
    (B : Subgroup (orbitProfileSymmetries Ω m U)) (hnatural : OrbitProfileFamilyNatural Ω m U P)
    [Fintype {K // P K}] :
    Nat.card (@orbitRel.Quotient B {K // P K} _ (subgroupRelabelAction B hnatural)) *
        Nat.card B =
      ∑ K : {K // P K}, Nat.card {w : B //
        relabelSubgroup ((w : orbitProfileSymmetries Ω m U) : Equiv.Perm (OrbitProfilePoints Ω m))
          K.1 = K.1} := by
  letI := subgroupRelabelAction B hnatural
  rw [card_orbits_mul_card_eq_sum_stabilizer]
  refine Finset.sum_congr rfl fun K _ ↦ Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ ?_)
  exact mem_stabilizer_iff.trans Subtype.ext_iff

/-- The orbits of a subgroup times its order are at most the orbits of the profile symmetries
times their order. -/
theorem card_orbits_subgroup_relabel_le {P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop}
    (B : Subgroup (orbitProfileSymmetries Ω m U)) (hnatural : OrbitProfileFamilyNatural Ω m U P) :
    Nat.card (@orbitRel.Quotient B {K // P K} _ (subgroupRelabelAction B hnatural)) *
        Nat.card B ≤
      Nat.card (@orbitRel.Quotient (orbitProfileSymmetries Ω m U) {K // P K} _
          (orbitProfileSymmetriesAction hnatural)) *
        Nat.card (orbitProfileSymmetries Ω m U) := by
  classical
  letI : Fintype {K // P K} := Fintype.ofFinite _
  letI := orbitProfileSymmetriesAction hnatural
  rw [card_orbits_subgroup_relabel_mul B hnatural, card_orbits_mul_card_eq_sum_stabilizer]
  refine Finset.sum_le_sum fun K _ ↦ Nat.card_le_card_of_injective
    (fun w ↦ ⟨w.1.1, mem_stabilizer_iff.mpr (Subtype.ext w.2)⟩) fun w w' h ↦ ?_
  have h' := Subtype.ext_iff.mp h
  exact Subtype.ext (Subtype.ext h')

/-- The orbits of a subgroup on a natural family are its orbits on two complementary natural
subfamilies. -/
theorem subgroup_orbits_split {P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop}
    (B : Subgroup (orbitProfileSymmetries Ω m U))
    (C : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop)
    (hP : OrbitProfileFamilyNatural Ω m U P)
    (hPC : OrbitProfileFamilyNatural Ω m U fun K ↦ P K ∧ C K)
    (hPN : OrbitProfileFamilyNatural Ω m U fun K ↦ P K ∧ ¬ C K) :
    Nat.card (@orbitRel.Quotient B {K // P K} _ (subgroupRelabelAction B hP)) =
      Nat.card (@orbitRel.Quotient B {K // P K ∧ C K} _ (subgroupRelabelAction B hPC)) +
        Nat.card (@orbitRel.Quotient B {K // P K ∧ ¬ C K} _ (subgroupRelabelAction B hPN)) := by
  classical
  letI : Fintype {K // P K} := Fintype.ofFinite _
  letI : Fintype {K // P K ∧ C K} := Fintype.ofFinite _
  letI : Fintype {K // P K ∧ ¬ C K} := Fintype.ofFinite _
  have hB : 0 < Nat.card B := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hB
  rw [add_mul, card_orbits_subgroup_relabel_mul B hP, card_orbits_subgroup_relabel_mul B hPC,
    card_orbits_subgroup_relabel_mul B hPN,
    ← Fintype.sum_subtype_add_sum_subtype (fun K : {K // P K} ↦ C K.1)
      (fun K : {K // P K} ↦ Nat.card {w : B //
        relabelSubgroup ((w : orbitProfileSymmetries Ω m U) :
          Equiv.Perm (OrbitProfilePoints Ω m)) K.1 = K.1})]
  congr 1
  · exact Fintype.sum_equiv (Equiv.subtypeSubtypeEquivSubtypeInter P C) _ _ fun K ↦ rfl
  · exact Fintype.sum_equiv (Equiv.subtypeSubtypeEquivSubtypeInter P fun K ↦ ¬ C K) _ _
      fun K ↦ rfl

end Finite

variable [Fintype ι] [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] (Q : LocalBinaryQuotients U)

open Classical in
/-- The symmetries with identity linear map, counted in a subgroup that contains them all. -/
theorem card_identity_subgroup (B : Subgroup (orbitProfileSymmetries Ω m U))
    (hB : ∀ w, profileSymmetryLinear Q w = LinearMap.id → w ∈ B) [Fintype B] :
    Nat.card {w : orbitProfileSymmetries Ω m U // profileSymmetryLinear Q w = LinearMap.id} =
      (Finset.univ.filter (fun w : B ↦ profileSymmetryLinear Q w.1 = LinearMap.id)).card := by
  classical
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun := fun w ↦ ⟨⟨w.1, hB w.1 w.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩
      invFun := fun w ↦ ⟨w.1.1, (Finset.mem_filter.mp w.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The lower orbit bound of `profileCanonical_orbits_bounds` for a subgroup that contains all
the symmetries with identity linear map. -/
theorem profileCanonical_subgroup_orbits_lower (B : Subgroup (orbitProfileSymmetries Ω m U))
    (hB : ∀ w, profileSymmetryLinear Q w = LinearMap.id → w ∈ B) :
    letI := subgroupRelabelAction B (profileCanonicalFull_natural (m := m) Q)
    Nat.card (ProfileCanonicalSubgroups (m := m) Q) *
        Nat.card {w : orbitProfileSymmetries Ω m U // profileSymmetryLinear Q w = LinearMap.id} ≤
      Nat.card (orbitRel.Quotient B (ProfileCanonicalSubgroups (m := m) Q)) * Nat.card B := by
  classical
  letI := profileCanonicalAction (m := m) Q
  letI := subgroupRelabelAction B (profileCanonicalFull_natural (m := m) Q)
  haveI : Fintype (ProfileCanonicalSubgroups (m := m) Q) := Fintype.ofFinite _
  haveI : Fintype (orbitProfileSymmetries Ω m U) := Fintype.ofFinite _
  haveI : Fintype B := Fintype.ofFinite _
  let T : Finset B := Finset.univ.filter (fun w ↦ profileSymmetryLinear Q w.1 = LinearMap.id)
  have hX : Nat.card (ProfileCanonicalSubgroups (m := m) Q) =
      (Finset.univ : Finset (ProfileCanonicalSubgroups (m := m) Q)).card := by
    rw [Nat.card_eq_fintype_card, Finset.card_univ]
  rw [card_identity_subgroup Q B hB, hX]
  refine card_mul_le_card_orbits_mul Finset.univ T fun K _ w hw ↦ Subtype.ext ?_
  change relabelSubgroup ((w : orbitProfileSymmetries Ω m U) :
    Equiv.Perm (OrbitProfilePoints Ω m)) K.1 = K.1
  rw [← coordinatePerm_symm w.1]
  exact relabel_eq_self_of_profileLinear_eq Q _ (Finset.mem_filter.mp hw).2 K.2.1 K.2.2

end Subgroups

end SymmetricSubgroupAsymptotics
