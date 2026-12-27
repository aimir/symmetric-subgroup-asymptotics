module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.S16TailFamilies
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.TailProfileNumerics
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassMoments

@[expose] public section

/-!
# Classes with a small tail over the S16 tail menu

`SmallTail N` holds for the subgroups of `S_{2N}` that are full on a mixed profile `(p, m)` with
tail half-support `C`, `1 ≤ C ≤ √N/4`, over the tail menu `TailAction`. They meet at most
`2^{-N/4} B~_0(2N)` classes for large `N` (`eventually_smallTail_classes_le`).

The classes met by an assembled profile family are at most the orbits of the profile symmetries on
its local family (`assembledOrbitProfileClasses_card_le`): every class is the class of a relabelled
model, and models in one orbit give one class. Unlike `assembledOrbitProfileClasses_card`, this
needs neither transitivity nor separation of the actions. Each profile then has at most
`w(p) F(m) tailProfileBound` classes (`tailProfileOrbits_le`, with the marks of
`tailFamily_marks`), and `eventually_tailClasses_le` sums over `p` with
`F = sum over m of F(m) ≤ (N + 1)^{|TailAction| + 2} 2^{C²}`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped BigOperators Classical
open Filter MulAction

namespace SymmetricSubgroupAsymptotics

/-! ### Classes of an assembled profile, without separation -/

section Profiles

variable {ι X : Type*} {Ω : ι → Type*} {m : ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}
  {P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop}

/-- The classes met by an assembled profile family are at most the orbits of the profile
symmetries on its local family. -/
theorem assembledOrbitProfileClasses_card_le [Finite {K // P K}]
    (hnatural : OrbitProfileFamilyNatural Ω m U P) :
    Nat.card (assembledOrbitProfileClasses P X) ≤
      Nat.card (@orbitRel.Quotient (orbitProfileSymmetries Ω m U) {K // P K} _
        (orbitProfileSymmetriesAction hnatural)) := by
  letI := orbitProfileSymmetriesAction hnatural
  rcases isEmpty_or_nonempty (OrbitProfilePoints Ω m ≃ X) with hX | hne
  · have : IsEmpty (assembledOrbitProfileClasses P X) :=
      ⟨fun ⟨_, ⟨_, e', _⟩, _⟩ ↦ hX.false e'⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  · obtain ⟨e⟩ := hne
    let f : orbitRel.Quotient (orbitProfileSymmetries Ω m U) {K // P K} →
        assembledOrbitProfileClasses P X := fun q ↦
      Quotient.liftOn q
        (fun K ↦ ⟨orbitProfileClassMap e K,
          ⟨⟨relabelSubgroup e K.val, e, K.val, K.property, rfl⟩, rfl⟩⟩)
        (fun K K' h ↦ by
          obtain ⟨w, hw⟩ := MulAction.mem_orbit_iff.mp h
          have hw' : relabelSubgroup (w : Equiv.Perm (OrbitProfilePoints Ω m)) K'.val = K.val :=
            congrArg Subtype.val hw
          apply Subtype.ext
          change subgroupConjClass (relabelSubgroup e K.val) =
            subgroupConjClass (relabelSubgroup e K'.val)
          rw [subgroupConjClass_eq_iff]
          refine ⟨(e.symm.trans (w : Equiv.Perm (OrbitProfilePoints Ω m))).trans e, ?_⟩
          rw [relabelSubgroup_trans, ← hw', relabelSubgroup_trans]
          have he : e.trans ((e.symm.trans (w : Equiv.Perm (OrbitProfilePoints Ω m))).trans e) =
              (w : Equiv.Perm (OrbitProfilePoints Ω m)).trans e := by
            ext x
            simp
          rw [he])
    refine Nat.card_le_card_of_surjective f ?_
    rintro ⟨c, ⟨H, e', K, hK, hH⟩, rfl⟩
    refine ⟨Quotient.mk _ ⟨K, hK⟩, ?_⟩
    apply Subtype.ext
    change orbitProfileClassMap e ⟨K, hK⟩ = subgroupConjClass H
    unfold orbitProfileClassMap
    rw [← hH, ← subgroupConjClass_relabel (e.symm.trans e') (relabelSubgroup e K),
      relabelSubgroup_trans]
    have he : e.trans (e.symm.trans e') = e' := by
      ext x
      simp
    rw [he]

end Profiles

namespace S16SmallTail

open S16TailMenu S16MixedProfile S16TailFamilies BinaryCarrierWord BinaryCarrierOccurrenceWord

/-! ### Tail counts -/

/-- The occurrences of a tail profile, in a fixed order. -/
def tailOccurrences (m : TailAction → ℕ) :
    Fin (Fintype.card (Σ i, Fin (m i))) ≃ Σ i, Fin (m i) :=
  (Fintype.equivFin _).symm

/-- The number of full tail subgroups over the tail profiles of half-support `C`. -/
def tailCount (C : ℕ) : ℝ :=
  ∑ m ∈ tailProfiles C, (Nat.card (Family (tailWord m (tailOccurrences m))) : ℝ)

theorem tailCount_nonneg (C : ℕ) : 0 ≤ tailCount C :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

theorem tailCount_le (C : ℕ) :
    tailCount C ≤ ((2 * C + 1 : ℕ) : ℝ) ^ (Fintype.card TailAction + 1) * eulerProduct⁻¹ *
      (2 : ℝ) ^ ((C : ℝ) ^ 2) := by
  unfold tailCount
  have he : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr euler_positive.le
  calc ∑ m ∈ tailProfiles C, (Nat.card (Family (tailWord m (tailOccurrences m))) : ℝ)
      ≤ ∑ _m ∈ tailProfiles C, (2 * (C : ℝ) + 1) * eulerProduct⁻¹ * (2 : ℝ) ^ ((C : ℝ) ^ 2) :=
        Finset.sum_le_sum fun m hm ↦ tailFamily_card_le m _ C (mem_tailProfiles.mp hm)
    _ = ((tailProfiles C).card : ℝ) *
          ((2 * (C : ℝ) + 1) * eulerProduct⁻¹ * (2 : ℝ) ^ ((C : ℝ) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * C + 1 : ℕ) : ℝ) ^ Fintype.card TailAction *
          ((2 * (C : ℝ) + 1) * eulerProduct⁻¹ * (2 : ℝ) ^ ((C : ℝ) ^ 2)) := by
        gcongr
        exact_mod_cast card_tailProfiles_le C
    _ = _ := by
        push_cast
        ring

/-! ### The classes of one mixed profile -/

/-- The classes of subgroups of `X` full on the mixed profile `(p, m)`. -/
abbrev profileClasses (p : CriticalProfile) (m : TailAction → ℕ) (X : Type) :
    Set (SubgroupConjClasses X) :=
  assembledOrbitProfileClasses (Ω := mixedPoints)
    (m := BinaryCarrierMixedProfile.multiplicity p m)
    (fun K ↦ OrbitProfileFull mixedAction 1 K ∧ True) X

theorem profileClasses_le (X : Type) (C k : ℕ) (p : CriticalProfile) (m : TailAction → ℕ)
    (hm : m ∈ tailProfiles C) (hC : 1 ≤ C) (hR : 2 ≤ p.rank)
    (ht : ∀ D : ℕ, p.rank ≤ D → rigidityBase D * (2 : ℝ) ^ (-(D : ℝ) / 16) ≤ 1)
    (hsmall : ∀ D : ℕ, p.rank ≤ D → (p.rank : ℝ) * 12 * largeRelationBase D ≤ 1 / 2)
    (hk : ((24 : ℝ) * p.rank) ^ 256 ≤ (2 : ℝ) ^ k) :
    (Nat.card (profileClasses p m X) : ℝ) ≤
      (p.classWeight : ℝ) * Nat.card (Family (tailWord m (tailOccurrences m))) *
        tailProfileBound p.rank (Fintype.card (CriticalProfileNonabelianIndex p)) C k := by
  have hnat : OrbitProfileFamilyNatural mixedPoints
      (BinaryCarrierMixedProfile.multiplicity p m) mixedAction
      (fun K ↦ OrbitProfileFull mixedAction 1 K ∧ True) :=
    fun w hw K hK ↦ ⟨orbitProfileFull_family_natural _ mixedAction w hw K hK.1, trivial⟩
  haveI := finite_subgroup_perm
    (X := OrbitProfilePoints mixedPoints (BinaryCarrierMixedProfile.multiplicity p m))
  have h1 := assembledOrbitProfileClasses_card_le (X := X) hnat
  have h2 := tailProfileOrbits_le tailPoints tailActionSubgroup p m tailAction_binary
    (tailOccurrences m) (P := fun _ ↦ True) hnat k C hR ht hsmall hk
    (fun H ↦ tailFamily_marks m (tailOccurrences m) C (mem_tailProfiles.mp hm) hC H)
  exact (Nat.cast_le.mpr h1).trans h2

/-! ### Small tails -/

/-- Subgroups of `S_{2N}` full on a mixed profile with a small nonempty tail. -/
def SmallTail (N : ℕ) (H : Subgroup (Equiv.Perm (Fin (2 * N)))) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ (C : ℝ) ≤ Real.sqrt N / 4 ∧ ∃ p ∈ criticalProfiles (N - C),
    ∃ m ∈ tailProfiles C,
      ∃ e : OrbitProfilePoints mixedPoints (BinaryCarrierMixedProfile.multiplicity p m) ≃
          Fin (2 * N),
        OrbitProfileFullOn mixedAction e H

/-- The subgroups with a small nonempty tail meet at most `2^{-N/4} B~_0(2N)` classes. -/
theorem eventually_smallTail_classes_le :
    ∀ᶠ N : ℕ in atTop, (Nat.card (familyClasses (SmallTail N)) : ℝ) ≤
      (2 : ℝ) ^ (-(N : ℝ) / 4) * classBenchmark 0 (2 * N) := by
  filter_upwards [eventually_tailClasses_le (Fintype.card TailAction + 2),
    eventually_ge_atTop (max 1 ⌈eulerProduct⁻¹⌉₊)] with N hN hN1
  have hN1' : 1 ≤ N := (le_max_left _ _).trans hN1
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1'
  have hφ : eulerProduct⁻¹ ≤ (N : ℝ) + 1 := by
    have h1 := Nat.le_ceil (eulerProduct⁻¹)
    have h2 : (⌈eulerProduct⁻¹⌉₊ : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN1
    linarith
  have hsqrt : Real.sqrt (N : ℝ) ≤ N := by
    have hss := Real.mul_self_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    have hs0 := Real.sqrt_nonneg (N : ℝ)
    nlinarith
  have hCN (C : ℕ) (hC : (C : ℝ) ≤ Real.sqrt N / 4) : 4 * (C : ℝ) ≤ N := by linarith
  haveI := finite_subgroup_perm (X := Fin (2 * N))
  let Cs := (Finset.Icc 1 N).filter fun C : ℕ ↦ (C : ℝ) ≤ Real.sqrt N / 4
  have hmemCs (C : ℕ) : C ∈ Cs ↔ 1 ≤ C ∧ (C : ℝ) ≤ Real.sqrt N / 4 := by
    simp only [Cs, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · exact fun h ↦ ⟨h.1.1, h.2⟩
    · intro h
      have h4 := hCN C h.2
      have hC : C ≤ N := by
        have : (C : ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) C]
        exact_mod_cast this
      exact ⟨⟨h.1, hC⟩, h.2⟩
  let I := Cs.sigma fun C ↦ criticalProfiles (N - C) ×ˢ tailProfiles C
  have hmemI (C : ℕ) (p : CriticalProfile) (m : TailAction → ℕ) :
      (⟨C, p, m⟩ : Σ _ : ℕ, CriticalProfile × (TailAction → ℕ)) ∈ I ↔
        (1 ≤ C ∧ (C : ℝ) ≤ Real.sqrt N / 4) ∧ p ∈ criticalProfiles (N - C) ∧
          m ∈ tailProfiles C := by
    simp only [I, Finset.mem_sigma, Finset.mem_product, hmemCs]
  let A : I → Set (SubgroupConjClasses (Fin (2 * N))) := fun q ↦
    profileClasses q.1.2.1 q.1.2.2 (Fin (2 * N))
  -- every class met by a small tail is met by one of the profile families
  have hmem : ∀ q : I, ∀ c ∈ A q, c ∈ familyClasses (SmallTail N) := by
    rintro ⟨⟨C, p, m⟩, hq⟩ c ⟨H, rfl⟩
    obtain ⟨⟨hC1, hCs⟩, hp, hm⟩ := (hmemI C p m).mp hq
    obtain ⟨e, he⟩ := AssembledOrbitProfileOn.full (fun K hK ↦ hK.1) H
    exact ⟨H.val, ⟨C, hC1, hCs, p, hp, m, hm, e, he⟩, rfl⟩
  let f : (Σ q : I, A q) → familyClasses (SmallTail N) := fun x ↦ ⟨x.2.1, hmem x.1 x.2.1 x.2.2⟩
  have hcover : Nat.card (familyClasses (SmallTail N)) ≤ Nat.card (Σ q : I, A q) := by
    refine Nat.card_le_card_of_surjective f ?_
    rintro ⟨c, H, ⟨C, hC1, hCs, p, hp, m, hm, e, hfull⟩, rfl⟩
    have hq := (hmemI C p m).mpr ⟨⟨hC1, hCs⟩, hp, hm⟩
    obtain ⟨e', K, hK, hH⟩ := ((assembledFullOrbitProfileEquiv (X := Fin (2 * N))
      (m := BinaryCarrierMixedProfile.multiplicity p m) mixedAction).symm ⟨H, e, hfull⟩).property
    exact ⟨⟨⟨⟨C, p, m⟩, hq⟩, subgroupConjClass H, ⟨H, e', K, ⟨hK, trivial⟩, hH⟩, rfl⟩, rfl⟩
  -- the bound of one profile
  let bound : (Σ _ : ℕ, CriticalProfile × (TailAction → ℕ)) → ℝ := fun x ↦
    (x.2.1.classWeight : ℝ) * Nat.card (Family (tailWord x.2.2 (tailOccurrences x.2.2))) *
      tailProfileBound x.2.1.rank (Fintype.card (CriticalProfileNonabelianIndex x.2.1)) x.1
        (tailShift (N - x.1))
  have hprofile : ∀ q : I, (Nat.card (A q) : ℝ) ≤ bound q.1 := by
    rintro ⟨⟨C, p, m⟩, hq⟩
    obtain ⟨⟨hC1, hCs⟩, hp, hm⟩ := (hmemI C p m).mp hq
    rw [mem_criticalProfiles] at hp
    obtain ⟨⟨h2, ht, hsm⟩, hk, -⟩ := hN C hC1 hCs
    exact profileClasses_le (Fin (2 * N)) C (tailShift (N - C)) p m hm hC1 (hp ▸ h2)
      (hp ▸ ht) (by rw [hp]; exact hsm) (by rw [hp]; exact hk)
  -- the sum over one tail size
  have hC : ∀ C ∈ Cs, ∑ y ∈ criticalProfiles (N - C) ×ˢ tailProfiles C, bound ⟨C, y⟩ ≤
      (2 : ℝ) ^ (-(N : ℝ) / 4) * classBenchmark 0 (2 * N) / ((N : ℝ) + 1) := by
    intro C hCmem
    obtain ⟨hC1, hCs⟩ := (hmemCs C).mp hCmem
    have h4 := hCN C hCs
    have hrest := (hN C hC1 hCs).2.2
    rw [Finset.sum_product]
    have hinner : ∀ p ∈ criticalProfiles (N - C), ∑ m ∈ tailProfiles C, bound ⟨C, p, m⟩ =
        (p.classWeight : ℝ) * tailCount C *
          tailProfileBound p.rank (Fintype.card (CriticalProfileNonabelianIndex p)) C
            (tailShift (N - C)) := by
      intro p _
      simp only [bound, tailCount, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl hinner]
    refine hrest (tailCount C) (tailCount_nonneg C) ?_ _ fun p _ ↦ le_rfl
    have h2C : ((2 * C + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) C]
    have h2C0 : (0 : ℝ) ≤ ((2 * C + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have he : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr euler_positive.le
    refine (tailCount_le C).trans ?_
    calc ((2 * C + 1 : ℕ) : ℝ) ^ (Fintype.card TailAction + 1) * eulerProduct⁻¹ *
          (2 : ℝ) ^ ((C : ℝ) ^ 2)
        ≤ ((N : ℝ) + 1) ^ (Fintype.card TailAction + 1) * ((N : ℝ) + 1) *
          (2 : ℝ) ^ ((C : ℝ) ^ 2) := by gcongr
      _ = ((N : ℝ) + 1) ^ (Fintype.card TailAction + 2) * (2 : ℝ) ^ ((C : ℝ) ^ 2) := by ring
  -- assembly
  have hB0 : 0 ≤ (2 : ℝ) ^ (-(N : ℝ) / 4) * classBenchmark 0 (2 * N) :=
    mul_nonneg (by positivity) (classBenchmark_pos 0 _).le
  calc (Nat.card (familyClasses (SmallTail N)) : ℝ)
      ≤ Nat.card (Σ q : I, A q) := by exact_mod_cast hcover
    _ = ∑ q : I, (Nat.card (A q) : ℝ) := by
        rw [Nat.card_sigma]
        push_cast
        rfl
    _ ≤ ∑ q : I, bound q.1 := Finset.sum_le_sum fun q _ ↦ hprofile q
    _ = ∑ x ∈ I, bound x := Finset.sum_coe_sort I bound
    _ = ∑ C ∈ Cs, ∑ y ∈ criticalProfiles (N - C) ×ˢ tailProfiles C, bound ⟨C, y⟩ :=
        Finset.sum_sigma _ _ _
    _ ≤ ∑ _C ∈ Cs, (2 : ℝ) ^ (-(N : ℝ) / 4) * classBenchmark 0 (2 * N) / ((N : ℝ) + 1) :=
        Finset.sum_le_sum hC
    _ = (Cs.card : ℝ) * ((2 : ℝ) ^ (-(N : ℝ) / 4) * classBenchmark 0 (2 * N) / ((N : ℝ) + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N : ℝ) + 1) * ((2 : ℝ) ^ (-(N : ℝ) / 4) * classBenchmark 0 (2 * N) / ((N : ℝ) + 1)) := by
        gcongr
        have hcard : Cs.card ≤ N := (Finset.card_filter_le _ _).trans (by simp)
        have : (Cs.card : ℝ) ≤ N := by exact_mod_cast hcard
        linarith
    _ = (2 : ℝ) ^ (-(N : ℝ) / 4) * classBenchmark 0 (2 * N) := by
        field_simp

end S16SmallTail

end SymmetricSubgroupAsymptotics
