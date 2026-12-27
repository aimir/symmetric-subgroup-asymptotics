module

public import SymmetricSubgroupAsymptotics.GroupTheory.OrbitProfileAssembly
public import SymmetricSubgroupAsymptotics.GroupTheory.SubgroupConjugacyClassCount

@[expose] public section

/-!
# Conjugacy classes of full orbit profiles

Two subgroups with the same full orbit profile are conjugate in the whole symmetric group
exactly when their local models are conjugate by a profile symmetry
(`orbitProfileClassMap_eq_iff`). So the conjugacy classes of a profile family correspond to
the orbits of the profile symmetries on the local family (`assembledOrbitProfileClasses_card`),
and the classes of a union of profiles are the disjoint union of the classes of each profile
(`assembledOrbitProfilesClasses_card`).
-/

set_option autoImplicit false
noncomputable section
open scoped Pointwise

namespace SymmetricSubgroupAsymptotics

/-- The conjugacy classes of subgroups of the permutation group of `X`. -/
abbrev SubgroupConjClasses (X : Type*) :=
  MulAction.orbitRel.Quotient (ConjAct (Equiv.Perm X)) (Subgroup (Equiv.Perm X))

/-- The conjugacy class of a subgroup. -/
def subgroupConjClass {X : Type*} (H : Subgroup (Equiv.Perm X)) : SubgroupConjClasses X :=
  Quotient.mk (MulAction.orbitRel _ _) H

theorem relabelSubgroup_eq_toConjAct_smul {X : Type*} (σ : Equiv.Perm X)
    (H : Subgroup (Equiv.Perm X)) : relabelSubgroup σ H = ConjAct.toConjAct σ • H := by
  ext p
  rw [mem_relabelSubgroup, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
    ConjAct.toConjAct_smul]
  have h : σ.symm.permCongr p = σ⁻¹ * p * σ⁻¹⁻¹ := by
    ext x
    simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  rw [h]

theorem subgroupConjClass_eq_iff {X : Type*} (H H' : Subgroup (Equiv.Perm X)) :
    subgroupConjClass H = subgroupConjClass H' ↔
      ∃ σ : Equiv.Perm X, relabelSubgroup σ H' = H := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
    refine ⟨ConjAct.ofConjAct g, ?_⟩
    rw [relabelSubgroup_eq_toConjAct_smul, ConjAct.toConjAct_ofConjAct, hg]
  · rintro ⟨σ, hσ⟩
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    exact MulAction.mem_orbit_iff.mpr
      ⟨ConjAct.toConjAct σ, by rw [← relabelSubgroup_eq_toConjAct_smul, hσ]⟩

/-- Relabelling a subgroup keeps its conjugacy class. -/
theorem subgroupConjClass_relabel {X : Type*} (σ : Equiv.Perm X) (H : Subgroup (Equiv.Perm X)) :
    subgroupConjClass (relabelSubgroup σ H) = subgroupConjClass H :=
  (subgroupConjClass_eq_iff _ _).mpr ⟨σ, rfl⟩

section Profiles

variable {ι X : Type*} {Ω : ι → Type*} {m : ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}
  {P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop}

/-- The profile symmetries act on a natural local family by relabelling. -/
def orbitProfileSymmetriesAction (hnatural : OrbitProfileFamilyNatural Ω m U P) :
    MulAction (orbitProfileSymmetries Ω m U) {K // P K} where
  smul w K := ⟨relabelSubgroup (w : Equiv.Perm (OrbitProfilePoints Ω m)) K.val,
    hnatural _ w.property _ K.property⟩
  one_smul K := Subtype.ext (relabelSubgroup_one K.val)
  mul_smul a b K := Subtype.ext
    (relabelSubgroup_mul (a : Equiv.Perm (OrbitProfilePoints Ω m)) b K.val).symm

theorem orbitProfileSymmetriesAction_smul_val (hnatural : OrbitProfileFamilyNatural Ω m U P)
    (w : orbitProfileSymmetries Ω m U) (K : {K // P K}) :
    (@HSMul.hSMul _ _ _ (@instHSMul _ _ (orbitProfileSymmetriesAction hnatural).toSMul)
      w K).val = relabelSubgroup (w : Equiv.Perm (OrbitProfilePoints Ω m)) K.val :=
  rfl

/-- The class of a relabelled local model. -/
def orbitProfileClassMap (e : OrbitProfilePoints Ω m ≃ X) (K : {K // P K}) :
    SubgroupConjClasses X :=
  subgroupConjClass (relabelSubgroup e K.val)

/-- Two relabelled local models are conjugate exactly when a profile symmetry carries one to
the other. -/
theorem orbitProfileClassMap_eq_iff [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    (hfull : ∀ K, P K → OrbitProfileFull U 1 K)
    (htrans : ∀ i (x y : Ω i), ∃ u : U i, (u : Equiv.Perm (Ω i)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (e : OrbitProfilePoints Ω m ≃ X) (K K' : {K // P K}) :
    orbitProfileClassMap e K = orbitProfileClassMap e K' ↔
      ∃ w : orbitProfileSymmetries Ω m U,
        relabelSubgroup (w : Equiv.Perm (OrbitProfilePoints Ω m)) K'.val = K.val := by
  unfold orbitProfileClassMap
  rw [subgroupConjClass_eq_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    have hτ : relabelSubgroup ((e.trans σ).trans e.symm) K'.val = K.val := by
      apply (relabelSubgroup e).injective
      rw [relabelSubgroup_trans, ← hσ, relabelSubgroup_trans]
      have he : ((e.trans σ).trans e.symm).trans e = e.trans σ := by
        ext x
        simp
      rw [he]
    have hq : orbitProfileLabelMap P (1, K) =
        orbitProfileLabelMap P ((e.trans σ).trans e.symm, K') := by
      change relabelSubgroup 1 K.val = relabelSubgroup ((e.trans σ).trans e.symm) K'.val
      rw [relabelSubgroup_one, hτ]
    obtain ⟨w, -, hw⟩ :=
      (orbitProfileLabelMap_eq_iff hfull htrans hsep ((e.trans σ).trans e.symm, K') (1, K)).mp hq
    refine ⟨w⁻¹, ?_⟩
    rw [Subgroup.coe_inv]
    exact hw.symm
  · rintro ⟨w, hw⟩
    refine ⟨(e.symm.trans (w : Equiv.Perm (OrbitProfilePoints Ω m))).trans e, ?_⟩
    rw [relabelSubgroup_trans, ← hw, relabelSubgroup_trans]
    have he : e.trans ((e.symm.trans (w : Equiv.Perm (OrbitProfilePoints Ω m))).trans e) =
        (w : Equiv.Perm (OrbitProfilePoints Ω m)).trans e := by
      ext x
      simp
    rw [he]

/-- The conjugacy classes met by an assembled profile family on `X`. -/
def assembledOrbitProfileClasses (P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop)
    (X : Type*) : Set (SubgroupConjClasses X) :=
  {c | ∃ H : AssembledOrbitProfileOn P X, subgroupConjClass H.val = c}

/-- The conjugacy classes of an assembled profile family correspond to the orbits of the
profile symmetries on the local family. -/
theorem assembledOrbitProfileClasses_card [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    (hfull : ∀ K, P K → OrbitProfileFull U 1 K)
    (hnatural : OrbitProfileFamilyNatural Ω m U P)
    (htrans : ∀ i (x y : Ω i), ∃ u : U i, (u : Equiv.Perm (Ω i)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (e : OrbitProfilePoints Ω m ≃ X) :
    Nat.card (assembledOrbitProfileClasses P X) =
      Nat.card (@MulAction.orbitRel.Quotient (orbitProfileSymmetries Ω m U) {K // P K} _
        (orbitProfileSymmetriesAction hnatural)) := by
  letI := orbitProfileSymmetriesAction hnatural
  have hrel (K K' : {K // P K}) :
      (MulAction.orbitRel (orbitProfileSymmetries Ω m U) {K // P K}) K K' ↔
        orbitProfileClassMap e K = orbitProfileClassMap e K' := by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
      orbitProfileClassMap_eq_iff hfull htrans hsep e]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, congrArg Subtype.val hw⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, Subtype.ext hw⟩
  let f : MulAction.orbitRel.Quotient (orbitProfileSymmetries Ω m U) {K // P K} →
      assembledOrbitProfileClasses P X := fun q ↦
    Quotient.liftOn q
      (fun K ↦ ⟨orbitProfileClassMap e K,
        ⟨⟨relabelSubgroup e K.val, e, K.val, K.property, rfl⟩, rfl⟩⟩)
      (fun K K' h ↦ Subtype.ext ((hrel K K').mp h))
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro q q'
    induction q using Quotient.inductionOn with
    | h K =>
      induction q' using Quotient.inductionOn with
      | h K' =>
        intro h
        exact Quotient.sound ((hrel K K').mpr (congrArg Subtype.val h))
  · rintro ⟨c, ⟨H, e', K, hK, hH⟩, rfl⟩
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

section Unions

variable {τ ι X : Type*} {Ω : ι → Type*} {m : τ → ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}
  {P : ∀ t, Subgroup (Equiv.Perm (OrbitProfilePoints Ω (m t))) → Prop}

/-- The conjugacy classes met by a union of assembled profile families on `X`. -/
def assembledOrbitProfilesClasses (m : τ → ι → ℕ)
    (P : ∀ t, Subgroup (Equiv.Perm (OrbitProfilePoints Ω (m t))) → Prop) (X : Type*) :
    Set (SubgroupConjClasses X) :=
  {c | ∃ H : AssembledOrbitProfilesOn m P X, subgroupConjClass H.val = c}

/-- A relabelled member of an assembled profile family is again a member. -/
def AssembledOrbitProfileOn.relabel {ι' : Type*} {Ω' : ι' → Type*} {m' : ι' → ℕ}
    {P' : Subgroup (Equiv.Perm (OrbitProfilePoints Ω' m')) → Prop}
    (σ : Equiv.Perm X) (H : AssembledOrbitProfileOn P' X) : AssembledOrbitProfileOn P' X :=
  ⟨relabelSubgroup σ H.val, by
    obtain ⟨e, K, hK, hH⟩ := H.property
    exact ⟨e.trans σ, K, hK, by rw [← relabelSubgroup_trans, hH]⟩⟩

/-- Different profiles meet different conjugacy classes. -/
theorem assembledOrbitProfileClasses_disjoint [∀ i, Nonempty (Ω i)] (hm : Function.Injective m)
    (hfull : ∀ t K, P t K → OrbitProfileFull U 1 K)
    (htrans : ∀ i (x y : Ω i), ∃ u : U i, (u : Equiv.Perm (Ω i)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U) {t s : τ}
    (H : AssembledOrbitProfileOn (P t) X) (H' : AssembledOrbitProfileOn (P s) X)
    (h : subgroupConjClass H.val = subgroupConjClass H'.val) : t = s := by
  obtain ⟨σ, hσ⟩ := (subgroupConjClass_eq_iff _ _).mp h
  apply hm
  exact assembledOrbitProfileOn_disjoint (hfull t) (hfull s) htrans hsep H (H'.relabel σ) hσ.symm

/-- The conjugacy classes of a union of distinct profiles are the disjoint union of the classes
of each profile. -/
theorem assembledOrbitProfilesClasses_card [Fintype τ] [Finite X] [∀ i, Nonempty (Ω i)]
    (hm : Function.Injective m)
    (hfull : ∀ t K, P t K → OrbitProfileFull U 1 K)
    (htrans : ∀ i (x y : Ω i), ∃ u : U i, (u : Equiv.Perm (Ω i)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U) :
    Nat.card (assembledOrbitProfilesClasses m P X) =
      ∑ t, Nat.card (assembledOrbitProfileClasses (P t) X) := by
  classical
  let f : (Σ t, assembledOrbitProfileClasses (P t) X) → assembledOrbitProfilesClasses m P X :=
    fun q ↦ ⟨q.2.val, by
      obtain ⟨H, hH⟩ := q.2.property
      exact ⟨⟨H.val, q.1, H.property⟩, hH⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨t, c, H, rfl⟩ ⟨s, c', H', rfl⟩ he
      have hc : subgroupConjClass H.val = subgroupConjClass H'.val := congrArg Subtype.val he
      obtain rfl := assembledOrbitProfileClasses_disjoint hm hfull htrans hsep H H' hc
      have hcc : (⟨subgroupConjClass H.val, H, rfl⟩ : assembledOrbitProfileClasses (P t) X) =
          ⟨subgroupConjClass H'.val, H', rfl⟩ := Subtype.ext hc
      rw [hcc]
    · rintro ⟨c, ⟨H, t, hH⟩, rfl⟩
      exact ⟨⟨t, ⟨subgroupConjClass H, ⟨⟨H, hH⟩, rfl⟩⟩⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma]

end Unions

end SymmetricSubgroupAsymptotics
