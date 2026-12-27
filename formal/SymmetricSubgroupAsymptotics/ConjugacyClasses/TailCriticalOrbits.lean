module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.TailSymmetrySums
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.SymmetrySubgroupOrbits
public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierMixedProfile

@[expose] public section

/-!
# Orbits of the critical symmetries on a mixed profile

A mixed profile has the critical actions and a tail of other 2-group actions. Its model
subgroups correspond to the subgroups of the critical coordinate group times the tail product
(`modelEquivTerminal`), and these split into a tail subgroup `H` and an actual subgroup of the
critical coordinate group times `H` (`terminalProductFamilyEquiv`).

The symmetries that fix every point of the tail form a subgroup of the profile symmetries
(`tailFixing`), equivalent to the symmetries of the critical profile (`tailFixingEquiv`): a
critical symmetry extends by the identity on the tail (`criticalExtension`). A subgroup of the
profile symmetries has at least as many orbits as the whole group
(`card_orbits_le_subgroup_orbits`).

An extended critical symmetry `c` acts on the critical coordinate group by `tailSymmetryMap p c`
and trivially on the tail product (`productEquiv_conj`). So if it fixes a model subgroup, the
actual subgroup of its tail fibre is invariant under `tailSymmetryMap p c × 1`
(`terminal_invariant_of_fixed`, `tailInvariant_of_map`). With Burnside's lemma, the orbits of
the profile symmetries times the number of critical symmetries are at most the sum, over the
critical symmetries `c` and the tail subgroups `H`, of the actual subgroups over `H` invariant
under `c` (`mixedOrbits_mul_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics

open MulAction BinaryCarrierWord BinaryCarrierOccurrenceWord BinaryCarrierMixedProfile

local instance tailSubgroupFinite {G : Type*} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

section SubgroupOrbits

variable {ι : Type*} {Ω : ι → Type*} {m : ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}

/-- A subgroup of the profile symmetries has at least as many orbits as the whole group. -/
theorem card_orbits_le_subgroup_orbits
    {P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop}
    (B : Subgroup (orbitProfileSymmetries Ω m U)) (hnatural : OrbitProfileFamilyNatural Ω m U P)
    [Finite {K // P K}] :
    Nat.card (@orbitRel.Quotient (orbitProfileSymmetries Ω m U) {K // P K} _
        (orbitProfileSymmetriesAction hnatural)) ≤
      Nat.card (@orbitRel.Quotient B {K // P K} _ (subgroupRelabelAction B hnatural)) := by
  letI := orbitProfileSymmetriesAction hnatural
  letI := subgroupRelabelAction B hnatural
  refine Nat.card_le_card_of_surjective
    (Quotient.map' id fun a b hab ↦ ?_) ?_
  · have hab' : a ∈ orbit B b := hab
    obtain ⟨g, hg⟩ := hab'
    show a ∈ orbit (orbitProfileSymmetries Ω m U) b
    exact ⟨(g : orbitProfileSymmetries Ω m U), hg⟩
  · intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact ⟨Quotient.mk'' x, rfl⟩

end SubgroupOrbits

section Mixed

variable {ι : Type} [Fintype ι] (Ω : ι → Type) [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
  (U : ∀ i, Subgroup (Equiv.Perm (Ω i))) (p : CriticalProfile) (m : ι → ℕ)

/-- The symmetries of a critical profile. -/
abbrev CriticalCoordinates (p : CriticalProfile) :=
  OrbitProfileCoordinates criticalActionPoints p.multiplicity criticalActionSubgroup

/-- The symmetries of the mixed profile. -/
abbrev MixedSymmetries :=
  orbitProfileSymmetries (points Ω) (multiplicity p m) (action Ω U)

/-- A critical symmetry, extended by the identity on the tail. -/
def criticalExtension (c : CriticalCoordinates p) :
    OrbitProfileCoordinates (points Ω) (multiplicity p m) (action Ω U) :=
  (fun i ↦ match i with
    | .inl i => c.1 i
    | .inr _ => 1,
   fun i ↦ match i with
    | .inl i => c.2 i
    | .inr _ => fun _ ↦ 1)

/-- The critical part of a symmetry of the mixed profile. -/
def criticalRestriction (d : OrbitProfileCoordinates (points Ω) (multiplicity p m) (action Ω U)) :
    CriticalCoordinates p :=
  (fun i ↦ d.1 (.inl i), fun i ↦ d.2 (.inl i))

theorem criticalRestriction_extension (c : CriticalCoordinates p) :
    criticalRestriction Ω U p m (criticalExtension Ω U p m c) = c := rfl

theorem criticalExtension_restriction
    {d : OrbitProfileCoordinates (points Ω) (multiplicity p m) (action Ω U)}
    (h : ∀ i : ι, d.1 (.inr i) = 1 ∧ ∀ j, d.2 (.inr i) j = 1) :
    criticalExtension Ω U p m (criticalRestriction Ω U p m d) = d := by
  apply Prod.ext
  · funext i
    cases i with
    | inl i => rfl
    | inr i => exact (h i).1.symm
  · funext i
    cases i with
    | inl i => rfl
    | inr i =>
      funext j
      exact ((h i).2 j).symm

/-- The symmetries of the mixed profile that fix every point of the tail. -/
def tailFixing : Subgroup (MixedSymmetries Ω U p m) where
  carrier := {w | ∀ (i : ι) (j : Fin (m i)) (x : Ω i),
    (w : Equiv.Perm (ModelPoints Ω p m)) ⟨.inr i, j, x⟩ = ⟨.inr i, j, x⟩}
  mul_mem' {a b} ha hb i j x := by
    show (a : Equiv.Perm (ModelPoints Ω p m)) ((b : Equiv.Perm (ModelPoints Ω p m)) ⟨.inr i, j, x⟩) = _
    rw [hb i j x, ha i j x]
  one_mem' i j x := rfl
  inv_mem' {a} ha i j x := by
    show (a : Equiv.Perm (ModelPoints Ω p m))⁻¹ ⟨.inr i, j, x⟩ = _
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (ha i j x).symm

/-- A symmetry fixing the tail has identity coordinates on the tail. -/
theorem tailFixing_coordinates {w : MixedSymmetries Ω U p m} (hw : w ∈ tailFixing Ω U p m)
    (i : ι) :
    ((orbitProfileSymmetriesEquiv (points Ω) (multiplicity p m) (action Ω U)).symm w).1
        (.inr i) = 1 ∧
      ∀ j, ((orbitProfileSymmetriesEquiv (points Ω) (multiplicity p m) (action Ω U)).symm w).2
        (.inr i) j = 1 := by
  set d := (orbitProfileSymmetriesEquiv (points Ω) (multiplicity p m) (action Ω U)).symm w
  have hperm : orbitProfileCoordinatePerm d = (w : Equiv.Perm (ModelPoints Ω p m)) :=
    coordinatePerm_symm w
  have key : ∀ (j : Fin (m i)) (x : Ω i), d.1 (.inr i) j = j ∧
      (d.2 (.inr i) j : Equiv.Perm (points Ω (.inr i))) x = x := by
    intro j x
    have h := hw i j x
    rw [← hperm] at h
    have h' : (⟨.inr i, d.1 (.inr i) j, (d.2 (.inr i) j : Equiv.Perm (points Ω (.inr i))) x⟩ :
        ModelPoints Ω p m) = ⟨.inr i, j, x⟩ := h
    exact Prod.ext_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
  constructor
  · apply Equiv.ext
    intro j
    exact (key j (Classical.arbitrary (Ω i))).1
  · intro j
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact (key j x).2

/-- The symmetries fixing the tail are the extended critical symmetries. -/
def tailFixingEquiv : tailFixing Ω U p m ≃ CriticalCoordinates p where
  toFun a := criticalRestriction Ω U p m
    ((orbitProfileSymmetriesEquiv (points Ω) (multiplicity p m) (action Ω U)).symm a.1)
  invFun c := ⟨orbitProfileSymmetriesEquiv (points Ω) (multiplicity p m) (action Ω U)
    (criticalExtension Ω U p m c), fun _ _ _ ↦ rfl⟩
  left_inv a := by
    apply Subtype.ext
    show orbitProfileSymmetriesEquiv (points Ω) (multiplicity p m) (action Ω U)
      (criticalExtension Ω U p m (criticalRestriction Ω U p m
        ((orbitProfileSymmetriesEquiv (points Ω) (multiplicity p m) (action Ω U)).symm a.1))) = a.1
    rw [criticalExtension_restriction Ω U p m (tailFixing_coordinates Ω U p m a.2),
      Equiv.apply_symm_apply]
  right_inv c := by
    show criticalRestriction Ω U p m
      ((orbitProfileSymmetriesEquiv (points Ω) (multiplicity p m) (action Ω U)).symm
        (orbitProfileSymmetriesEquiv (points Ω) (multiplicity p m) (action Ω U)
          (criticalExtension Ω U p m c))) = c
    rw [Equiv.symm_apply_apply]
    rfl

theorem tailFixingEquiv_symm_coe (c : CriticalCoordinates p) :
    ((((tailFixingEquiv Ω U p m).symm c : tailFixing Ω U p m) : MixedSymmetries Ω U p m) :
      Equiv.Perm (ModelPoints Ω p m)) = orbitProfileCoordinatePerm (criticalExtension Ω U p m c) :=
  rfl

variable (hU : ∀ i, IsPGroup 2 (U i)) {L : ℕ} (occurrences : Fin L ≃ (Σ i, Fin (m i)))

/-- An extended critical symmetry acts on the critical coordinate group by `tailSymmetryMap p c`
and trivially on the tail product. -/
theorem productEquiv_conj (c : CriticalCoordinates p)
    (y : OrbitProfileProductGroup (multiplicity p m) (action Ω U)) :
    BinaryCarrierCriticalOccurrence.productEquiv p (localFactor Ω U hU) m occurrences
        ((OrbitProfileProductSum.equiv (multiplicity p m) (action Ω U))
          (profileProductConj (criticalExtension Ω U p m c) y)) =
      (tailSymmetryMap p c
          (BinaryCarrierCriticalOccurrence.productEquiv p (localFactor Ω U hU) m occurrences
            ((OrbitProfileProductSum.equiv (multiplicity p m) (action Ω U)) y)).1,
        (BinaryCarrierCriticalOccurrence.productEquiv p (localFactor Ω U hU) m occurrences
          ((OrbitProfileProductSum.equiv (multiplicity p m) (action Ω U)) y)).2) := by
  apply Prod.ext
  · show (criticalProfileProductEquiv p)
        (fun i ↦ profileProductConj (criticalExtension Ω U p m c) y (.inl i)) =
      (criticalProfileProductEquiv p) (profileProductConj c ((criticalProfileProductEquiv p).symm
        ((criticalProfileProductEquiv p) (fun i ↦ y (.inl i)))))
    rw [MulEquiv.symm_apply_apply]
    rfl
  · show (occurrenceEquiv (localFactor Ω U hU) m occurrences).symm
        (fun i ↦ profileProductConj (criticalExtension Ω U p m c) y (.inr i)) =
      (occurrenceEquiv (localFactor Ω U hU) m occurrences).symm (fun i ↦ y (.inr i))
    congr 1

variable {P : Subgroup (Equiv.Perm (ModelPoints Ω p m)) → Prop}

/-- If an extended critical symmetry fixes a model subgroup, its terminal subgroup is invariant
under `tailSymmetryMap p c × 1`. -/
theorem terminal_invariant_of_fixed (c : CriticalCoordinates p) (K : ModelFamily Ω U p m P)
    (hfix : relabelSubgroup (orbitProfileCoordinatePerm (criticalExtension Ω U p m c)) K.1 = K.1) :
    ∀ z ∈ (modelEquivTerminal Ω U hU p m occurrences P K).1,
      ((tailSymmetryMap p c z.1, z.2) : CriticalProfileCoordinateGroup p ×
        Product (occurrenceWord (localFactor Ω U hU) m occurrences)) ∈
        (modelEquivTerminal Ω U hU p m occurrences P K).1 := by
  set K₀ := K.1.comap (orbitProfileProductAction (multiplicity p m) (action Ω U)) with hK₀def
  have hX : (modelEquivTerminal Ω U hU p m occurrences P K).1 =
      (K₀.map (OrbitProfileProductSum.equiv (multiplicity p m) (action Ω U)).toMonoidHom).map
        (BinaryCarrierCriticalOccurrence.productEquiv p (localFactor Ω U hU) m
          occurrences).toMonoidHom := rfl
  have hK : K₀.map (orbitProfileProductAction (multiplicity p m) (action Ω U)) = K.1 :=
    Subgroup.map_comap_eq_self (orbitProfileFull_le_product_range K.2.1)
  have hrel := relabelSubgroup_map_of_conj
    (orbitProfileProductAction (multiplicity p m) (action Ω U))
    (profileProductConj (criticalExtension Ω U p m c))
    (orbitProfileCoordinatePerm (criticalExtension Ω U p m c))
    (orbitProfileProductAction_conj (criticalExtension Ω U p m c)) K₀
  have hconj : ∀ y ∈ K₀, profileProductConj (criticalExtension Ω U p m c) y ∈ K₀ := by
    intro y hy
    have h1 : orbitProfileProductAction (multiplicity p m) (action Ω U)
        (profileProductConj (criticalExtension Ω U p m c) y) ∈
        (K₀.map (profileProductConj (criticalExtension Ω U p m c))).map
          (orbitProfileProductAction (multiplicity p m) (action Ω U)) :=
      Subgroup.mem_map_of_mem _ (Subgroup.mem_map_of_mem _ hy)
    rw [← hrel, hK, hfix] at h1
    exact h1
  rw [hX]
  intro z hz
  obtain ⟨z', hz', rfl⟩ := Subgroup.mem_map.mp hz
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hz'
  refine Subgroup.mem_map.mpr ⟨_, Subgroup.mem_map_of_mem _ (hconj y hy), ?_⟩
  exact productEquiv_conj Ω U p m hU occurrences c y

end Mixed

/-- The tail fibre of an invariant subgroup is invariant. -/
theorem tailInvariant_of_map {κ : Type} [Fintype κ] {a : ℕ} {s : κ → Bool} {B : Type} [Group B]
    (L : Subgroup B) (ψ : CriticalProductGroup a s →* CriticalProductGroup a s)
    (J : Subgroup (CriticalProductGroup a s × L)) (X : Subgroup (CriticalProductGroup a s × B))
    (hJ : J.map (SubdirectTailImage.inclusion L) = X)
    (hX : ∀ z ∈ X, ((ψ z.1, z.2) : CriticalProductGroup a s × B) ∈ X) :
    TailInvariant a s L ψ J := by
  intro x hx
  have h1 : SubdirectTailImage.inclusion L x ∈ X := hJ ▸ Subgroup.mem_map_of_mem _ hx
  have h2 := hX _ h1
  rw [← hJ] at h2
  obtain ⟨x', hx', he⟩ := Subgroup.mem_map.mp h2
  have hx'' : x' = (ψ x.1, x.2) := SubdirectTailImage.inclusion_injective L (he.trans rfl)
  rw [hx''] at hx'
  exact hx'

section Burnside

variable {ι : Type} [Fintype ι] (Ω : ι → Type) [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
  (U : ∀ i, Subgroup (Equiv.Perm (Ω i))) (p : CriticalProfile) (m : ι → ℕ)
  (hU : ∀ i, IsPGroup 2 (U i)) {L : ℕ} (occurrences : Fin L ≃ (Σ i, Fin (m i)))
  {P : Subgroup (Equiv.Perm (ModelPoints Ω p m)) → Prop}

attribute [local instance] Fintype.ofFinite

/-- The model subgroups fixed by an extended critical symmetry `c` number at most the actual
subgroups over the tail subgroups that are invariant under `c`. -/
theorem card_fixed_le (c : CriticalCoordinates p) :
    (Nat.card {K : ModelFamily Ω U p m P //
      relabelSubgroup (orbitProfileCoordinatePerm (criticalExtension Ω U p m c)) K.1 = K.1} : ℝ) ≤
      ∑ H : Family (occurrenceWord (localFactor Ω U hU) m occurrences),
        (Nat.card {J : TerminalActualSubgroups p.abelianRank (criticalProfileNonabelianChoice p)
            H.1 //
          TailInvariant p.abelianRank (criticalProfileNonabelianChoice p) H.1
            (tailSymmetryMap p c) J.1} : ℝ) := by
  set w := occurrenceWord (localFactor Ω U hU) m occurrences
  let Fam := Σ H : Family w,
    {J : TerminalActualSubgroups p.abelianRank (criticalProfileNonabelianChoice p) H.1 //
      TailInvariant p.abelianRank (criticalProfileNonabelianChoice p) H.1
        (tailSymmetryMap p c) J.1}
  let Φ := modelEquivTerminal Ω U hU p m occurrences P
  let Ψ := terminalProductFamilyEquiv p.abelianRank (criticalProfileNonabelianChoice p) w
    (terminalPredicate Ω U hU p m occurrences P)
  let F : {K : ModelFamily Ω U p m P //
      relabelSubgroup (orbitProfileCoordinatePerm (criticalExtension Ω U p m c)) K.1 = K.1} →
      Fam := fun K ↦
    ⟨(Ψ (Φ K.1)).1, ⟨(Ψ (Φ K.1)).2.1,
      tailInvariant_of_map (Ψ (Φ K.1)).1.1 (tailSymmetryMap p c) (Ψ (Φ K.1)).2.1.1 (Φ K.1).1
        (terminalProductFamilyEquiv_decode _ _ w _ (Φ K.1))
        (terminal_invariant_of_fixed Ω U p m hU occurrences c K.1 K.2)⟩⟩
  let g : Fam → Subgroup (Equiv.Perm (ModelPoints Ω p m)) := fun z ↦
    decodeTerminal Ω U hU p m occurrences (z.2.1.1.map (SubdirectTailImage.inclusion z.1.1))
  have hg : ∀ K, g (F K) = K.1.1 := by
    intro K
    show decodeTerminal Ω U hU p m occurrences
      ((Ψ (Φ K.1)).2.1.1.map (SubdirectTailImage.inclusion (Ψ (Φ K.1)).1.1)) = K.1.1
    rw [terminalProductFamilyEquiv_decode]
    exact modelEquivTerminal_reconstruct Ω U hU p m occurrences P K.1
  have hF : Function.Injective F := by
    intro K K' h
    have h' := congrArg g h
    rw [hg, hg] at h'
    exact Subtype.ext (Subtype.ext h')
  have hcard := Nat.card_le_card_of_injective F hF
  rw [Nat.card_sigma] at hcard
  exact_mod_cast hcard

/-- Burnside's lemma over the symmetries fixing the tail: the orbits of the profile symmetries
times the number of critical symmetries are at most the sum, over the critical symmetries `c`
and the tail subgroups `H`, of the actual subgroups over `H` invariant under `c`. -/
theorem mixedOrbits_mul_le
    (hnatural : OrbitProfileFamilyNatural (points Ω) (multiplicity p m) (action Ω U)
      (fun K ↦ OrbitProfileFull (action Ω U) 1 K ∧ P K)) :
    (Nat.card (@orbitRel.Quotient (MixedSymmetries Ω U p m) (ModelFamily Ω U p m P) _
        (orbitProfileSymmetriesAction hnatural)) : ℝ) * Nat.card (CriticalCoordinates p) ≤
      ∑ c : CriticalCoordinates p,
        ∑ H : Family (occurrenceWord (localFactor Ω U hU) m occurrences),
          (Nat.card {J : TerminalActualSubgroups p.abelianRank (criticalProfileNonabelianChoice p)
              H.1 //
            TailInvariant p.abelianRank (criticalProfileNonabelianChoice p) H.1
              (tailSymmetryMap p c) J.1} : ℝ) := by
  have hW := card_orbits_le_subgroup_orbits (tailFixing Ω U p m) hnatural
  letI := subgroupRelabelAction (tailFixing Ω U p m) hnatural
  have hB := card_orbits_mul_le_sum (A := tailFixing Ω U p m) (X := ModelFamily Ω U p m P)
    (fun a K ↦ relabelSubgroup (((a : MixedSymmetries Ω U p m) :
      Equiv.Perm (ModelPoints Ω p m))) K.1 = K.1)
    (fun K a ha ↦ congrArg Subtype.val (mem_stabilizer_iff.mp ha))
  have hA : Nat.card (tailFixing Ω U p m) = Nat.card (CriticalCoordinates p) :=
    Nat.card_congr (tailFixingEquiv Ω U p m)
  have hfix : ∀ c : CriticalCoordinates p,
      ((Finset.univ.filter (fun K : ModelFamily Ω U p m P ↦
        relabelSubgroup ((((tailFixingEquiv Ω U p m).symm c : tailFixing Ω U p m) :
          MixedSymmetries Ω U p m) : Equiv.Perm (ModelPoints Ω p m)) K.1 = K.1)).card : ℝ) =
        Nat.card {K : ModelFamily Ω U p m P //
          relabelSubgroup (orbitProfileCoordinatePerm (criticalExtension Ω U p m c)) K.1 =
            K.1} := by
    intro c
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  calc
    _ ≤ (Nat.card (orbitRel.Quotient (tailFixing Ω U p m) (ModelFamily Ω U p m P)) : ℝ) *
        Nat.card (tailFixing Ω U p m) := by
      rw [hA]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (Nat.cast_nonneg _)
    _ ≤ ∑ a : tailFixing Ω U p m,
        ((Finset.univ.filter (fun K : ModelFamily Ω U p m P ↦
          relabelSubgroup (((a : MixedSymmetries Ω U p m) :
            Equiv.Perm (ModelPoints Ω p m))) K.1 = K.1)).card : ℝ) := by
      exact_mod_cast hB
    _ = ∑ c : CriticalCoordinates p,
        ((Finset.univ.filter (fun K : ModelFamily Ω U p m P ↦
          relabelSubgroup ((((tailFixingEquiv Ω U p m).symm c : tailFixing Ω U p m) :
            MixedSymmetries Ω U p m) : Equiv.Perm (ModelPoints Ω p m)) K.1 = K.1)).card : ℝ) :=
      Fintype.sum_equiv (tailFixingEquiv Ω U p m) _ _ fun a ↦ by
        rw [Equiv.symm_apply_apply]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro c _
      rw [hfix c]
      exact card_fixed_le Ω U p m hU occurrences c

end Burnside

end SymmetricSubgroupAsymptotics
