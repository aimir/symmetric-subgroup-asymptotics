module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.MarkerClassSums
public import SymmetricSubgroupAsymptotics.OrderMoments.OddMarkerOrderIncidence

@[expose] public section

/-!
# Class sums of the natural `S₃` marker family

The class form of `OddMarkerOrderIncidence.natural_orderSum_le`. On one exterior profile, the
odd models (one natural `S₃` orbit, `p` pairs and the exterior) correspond to the binary models
with `p + 1` pairs by contracting the marker to its sign (`OddMarkerPairModelEquiv.modelEquiv`),
and the order drops by a factor `3`. The contraction is the map of model subgroups induced by a
homomorphism of product groups, which intertwines a symmetry of the rest profile, extended by the
identity on the marker, with the same symmetry extended by the identity on the new pair
(`contractionHom_conj`). So the contraction commutes with the rest symmetries
(`modelEquiv_smul`), and the orbit sum of `|K|^s` over the odd models is `3^s` times the orbit sum
over the binary models under the rest symmetries, which is at most `2(p+1)` times the orbit sum
under all the binary symmetries (`orbitSum_odd_le`).

With class pointing (`fullClassFamily_le_orbitSum`) and the identification of full-model orbits
with classes (`orbitSum_full_le_classSum`), the odd family of one profile has class sum at most
`3^s · 2(p+1)` times the class sum of the binary family (`oddClassFamily_le`). The binary
families of distinct selected profiles are disjoint and consist of noncritical binary subgroups,
so the natural marker family of degree `2N+1` has class sum at most `2N·3^s` times the class sum
of the noncritical binary subgroups of degree `2N` (`natural_classSum_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

open MulAction OrderMoments

/-- Class sums of families with pairwise distinct members, all inside one family `G`, add up to
at most the class sum of `G`. -/
theorem sum_familyClassSum_le_of_subset {X : Type*} [Finite X] (s : ℕ) {τ : Type*} [Fintype τ]
    (F : τ → Set (Subgroup (Equiv.Perm X))) (G : Set (Subgroup (Equiv.Perm X)))
    (hsub : ∀ t, F t ⊆ G) (hinj : Function.Injective (fun z : (Σ t, F t) ↦ z.2.1)) :
    ∑ t, familyClassSum s (F t) ≤ familyClassSum s G := by
  haveI := finite_subgroup_perm (X := X)
  let φ : (Σ t, F t) → G := fun z ↦ ⟨z.2.1, hsub z.1 z.2.2⟩
  have hφ : Function.Injective φ := fun z z' h ↦ hinj (congrArg Subtype.val h)
  have h := finsum_le_of_injective hφ (v := fun z : (Σ t, F t) ↦ classTerm s z.2.1)
    (fun H ↦ classTerm_nonneg s H.1) (fun _ ↦ le_rfl)
  rw [finsum_sigma_eq, finsum_eq_sum_of_fintype] at h
  exact h

/-! ### Full profile families -/

section FullFamilies

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]

/-- The subgroups of `Perm X` that are relabelled full models of a profile. -/
def fullClassFamily (m : ι → ℕ) (U : ∀ i, Subgroup (Equiv.Perm (Ω i))) (X : Type*) :
    Set (Subgroup (Equiv.Perm X)) :=
  {H | ∃ e : OrbitProfilePoints Ω m ≃ X, ∃ K, OrbitProfileFull U 1 K ∧ relabelSubgroup e K = H}

theorem fullClassFamily_relabel (m : ι → ℕ) (U : ∀ i, Subgroup (Equiv.Perm (Ω i))) {X : Type*}
    (σ : Equiv.Perm X) (H : Subgroup (Equiv.Perm X)) (hH : H ∈ fullClassFamily m U X) :
    relabelSubgroup σ H ∈ fullClassFamily m U X := by
  obtain ⟨e, K, hK, rfl⟩ := hH
  exact ⟨e.trans σ, K, hK, (relabelSubgroup_trans e σ K).symm⟩

/-- Class pointing for a full profile family, through any group of symmetries. -/
theorem fullClassFamily_le_orbitSum (m : ι → ℕ) (U : ∀ i, Subgroup (Equiv.Perm (Ω i)))
    {A : Type*} [Group A] [Finite A] (θ : A →* orbitProfileSymmetries Ω m U) {X : Type*}
    [Finite X] (c₀ : OrbitProfilePoints Ω m ≃ X) (s : ℕ) :
    familyClassSum s (fullClassFamily m U X) ≤
      @orbitSum A _ _ (fullModelAction θ)
        (fun K : {K // OrbitProfileFull (m := m) U 1 K} ↦ (Nat.card K.1 : ℝ) ^ s) := by
  letI := fullModelAction θ
  haveI := finite_subgroup_perm (X := OrbitProfilePoints Ω m)
  refine familyClassSum_le_orbitSum s (· ∈ fullClassFamily m U X) (fullClassFamily_relabel m U)
    (fun K : {K // OrbitProfileFull (m := m) U 1 K} ↦ relabelSubgroup c₀ K.1)
    (fun K ↦ ⟨c₀, K.1, K.2, rfl⟩) ?_ ?_ ?_ (fun _ ↦ by positivity) ?_
  · rintro H ⟨e, K, hK, rfl⟩
    refine ⟨⟨K, hK⟩, c₀.symm.trans e, ?_⟩
    change relabelSubgroup (c₀.symm.trans e) (relabelSubgroup c₀ K) = relabelSubgroup e K
    have e1 : c₀.trans (c₀.symm.trans e) = e := by
      ext x
      simp
    rw [relabelSubgroup_trans c₀ (c₀.symm.trans e), e1]
  · intro a K
    refine ⟨c₀.symm.trans (((θ a : orbitProfileSymmetries Ω m U) :
      Equiv.Perm (OrbitProfilePoints Ω m)).trans c₀), ?_⟩
    change relabelSubgroup c₀ (relabelSubgroup ((θ a : orbitProfileSymmetries Ω m U) :
        Equiv.Perm (OrbitProfilePoints Ω m)) K.1) =
      relabelSubgroup (c₀.symm.trans (((θ a : orbitProfileSymmetries Ω m U) :
        Equiv.Perm (OrbitProfilePoints Ω m)).trans c₀)) (relabelSubgroup c₀ K.1)
    have e2 : c₀.trans (c₀.symm.trans (((θ a : orbitProfileSymmetries Ω m U) :
        Equiv.Perm (OrbitProfilePoints Ω m)).trans c₀)) =
        ((θ a : orbitProfileSymmetries Ω m U) : Equiv.Perm (OrbitProfilePoints Ω m)).trans c₀ := by
      ext x
      simp
    rw [relabelSubgroup_trans _ c₀ K.1, relabelSubgroup_trans c₀ _ K.1, e2]
  · intro a K
    change (Nat.card (relabelSubgroup ((θ a : orbitProfileSymmetries Ω m U) :
      Equiv.Perm (OrbitProfilePoints Ω m)) K.1) : ℝ) ^ s = _
    rw [card_relabelSubgroup_eq]
  · intro K
    change (Nat.card (relabelSubgroup c₀ K.1) : ℝ) ^ s ≤ _
    rw [card_relabelSubgroup_eq]

/-- The orbit sum over the full models under all the profile symmetries is at most the class
sum of the relabelled family: two relabelled full models are conjugate only through a profile
symmetry. -/
theorem orbitSum_full_le_classSum (m : ι → ℕ) (U : ∀ i, Subgroup (Equiv.Perm (Ω i)))
    (htrans : ∀ i (x y : Ω i), ∃ u : U i, (u : Equiv.Perm (Ω i)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U) {X : Type*} [Finite X]
    (e : OrbitProfilePoints Ω m ≃ X) (s : ℕ) :
    @orbitSum (orbitProfileSymmetries Ω m U) _ _
        (orbitProfileSymmetriesAction (orbitProfileFull_family_natural m U))
        (fun K : {K // OrbitProfileFull (m := m) U 1 K} ↦ (Nat.card K.1 : ℝ) ^ s) ≤
      familyClassSum s (fullClassFamily m U X) := by
  let F := fullClassFamily m U X
  have hP := fullClassFamily_relabel m U (X := X)
  letI := orbitProfileSymmetriesAction (orbitProfileFull_family_natural m U)
  letI := relabelFamilyAction (· ∈ F) hP
  haveI := finite_subgroup_perm (X := X)
  haveI := finite_subgroup_perm (X := OrbitProfilePoints Ω m)
  let φ : {K // OrbitProfileFull (m := m) U 1 K} → {H // H ∈ F} :=
    fun K ↦ ⟨relabelSubgroup e K.1, e, K.1, K.2, rfl⟩
  have hf : ∀ (a : orbitProfileSymmetries Ω m U) K,
      φ (a • K) ∈ orbit (Equiv.Perm X) (φ K) := by
    intro a K
    refine mem_orbit_iff.mpr ⟨e.symm.trans (a.1.trans e), Subtype.ext ?_⟩
    change relabelSubgroup (e.symm.trans (a.1.trans e)) (relabelSubgroup e K.1) =
      relabelSubgroup e (relabelSubgroup a.1 K.1)
    have e2 : e.trans (e.symm.trans (a.1.trans e)) = a.1.trans e := by
      ext x
      simp
    rw [relabelSubgroup_trans e (e.symm.trans (a.1.trans e)) K.1,
      relabelSubgroup_trans a.1 e K.1, e2]
  have hinj : ∀ K K', φ K ∈ orbit (Equiv.Perm X) (φ K') →
      K ∈ orbit (orbitProfileSymmetries Ω m U) K' := by
    intro K K' h
    obtain ⟨σ, hσ⟩ := mem_orbit_iff.mp h
    have hσ' := congrArg Subtype.val hσ
    change relabelSubgroup σ (relabelSubgroup e K'.1) = relabelSubgroup e K.1 at hσ'
    obtain ⟨w, hw⟩ := (orbitProfileClassMap_eq_iff
      (P := fun K ↦ OrbitProfileFull (m := m) U 1 K) (fun _ h ↦ h) htrans hsep e K K').mp
      ((subgroupConjClass_eq_iff (relabelSubgroup e K.1) (relabelSubgroup e K'.1)).mpr ⟨σ, hσ'⟩)
    exact mem_orbit_iff.mpr ⟨w, Subtype.ext hw⟩
  have h := orbitSum_le_of_orbit_injective φ hf hinj
    (w' := fun H : {H // H ∈ F} ↦ (Nat.card H.1 : ℝ) ^ s)
    (fun σ H ↦ by
      change (Nat.card (relabelSubgroup σ H.1) : ℝ) ^ s = _
      rw [card_relabelSubgroup_eq])
    (fun H ↦ by positivity)
  have hfun : (fun K : {K // OrbitProfileFull (m := m) U 1 K} ↦ (Nat.card K.1 : ℝ) ^ s) =
      fun K ↦ (Nat.card (φ K).1 : ℝ) ^ s := by
    funext K
    change _ = (Nat.card (relabelSubgroup e K.1) : ℝ) ^ s
    rw [card_relabelSubgroup_eq]
  rw [hfun]
  exact h.trans_eq (familyClassSum_eq_orbitSum s (· ∈ F) hP).symm

end FullFamilies

/-! ### The new pair first -/

namespace OddMarkerClass

/-- A permutation of the last `p` of `p + 1` positions. -/
def consPerm {p : ℕ} (π : Equiv.Perm (Fin p)) : Equiv.Perm (Fin (p + 1)) where
  toFun := Fin.cases 0 fun k ↦ (π k).succ
  invFun := Fin.cases 0 fun k ↦ (π.symm k).succ
  left_inv j := by
    induction j using Fin.cases with
    | zero => simp
    | succ k => simp
  right_inv j := by
    induction j using Fin.cases with
    | zero => simp
    | succ k => simp

@[simp] theorem consPerm_zero {p : ℕ} (π : Equiv.Perm (Fin p)) : consPerm π 0 = 0 := rfl

@[simp] theorem consPerm_succ {p : ℕ} (π : Equiv.Perm (Fin p)) (k : Fin p) :
    consPerm π k.succ = (π k).succ := rfl

@[simp] theorem consPerm_symm_zero {p : ℕ} (π : Equiv.Perm (Fin p)) : (consPerm π).symm 0 = 0 :=
  rfl

@[simp] theorem consPerm_symm_succ {p : ℕ} (π : Equiv.Perm (Fin p)) (k : Fin p) :
    (consPerm π).symm k.succ = (π.symm k).succ := rfl

theorem consPerm_mul {p : ℕ} (π π' : Equiv.Perm (Fin p)) :
    consPerm (π * π') = consPerm π * consPerm π' := by
  apply Equiv.ext
  intro j
  induction j using Fin.cases with
  | zero => rfl
  | succ k => rfl

/-- Normalizer coordinates of the pairs, with the identity on the new first pair. -/
def consNormalizers {p : ℕ} (n : Fin p → MarkerClass.PairNormalizer) :
    Fin (p + 1) → MarkerClass.PairNormalizer :=
  Fin.cons 1 n

@[simp] theorem consNormalizers_zero {p : ℕ} (n : Fin p → MarkerClass.PairNormalizer) :
    consNormalizers n 0 = 1 := rfl

@[simp] theorem consNormalizers_succ {p : ℕ} (n : Fin p → MarkerClass.PairNormalizer)
    (k : Fin p) : consNormalizers n k.succ = n k := rfl

theorem consNormalizers_mul {p : ℕ} (n n' : Fin p → MarkerClass.PairNormalizer)
    (π : Equiv.Perm (Fin p)) (j : Fin (p + 1)) :
    consNormalizers (fun k ↦ n (π k) * n' k) j =
      consNormalizers n (consPerm π j) * consNormalizers n' j := by
  induction j using Fin.cases with
  | zero => exact (mul_one 1).symm
  | succ k => rfl

open OddMarkerPairModelEquiv MarkerClass

variable {α : Type} [Fintype α] (Ω : α → Type) [∀ a, Fintype (Ω a)] [∀ a, Nonempty (Ω a)]
  (m : α → ℕ) (U : ∀ a, Subgroup (Equiv.Perm (Ω a))) (p : ℕ)

/-- Rest coordinates, extended by the identity on a new pair placed first. -/
def consExtension (c : RestCoordinates Ω m U p) : RestCoordinates Ω m U (p + 1) :=
  (fun i ↦ match i with
    | .inl u => consPerm (p := p) (c.1 (.inl u))
    | .inr a => c.1 (.inr a),
   fun i ↦ match i with
    | .inl u => consNormalizers (p := p) (c.2 (.inl u))
    | .inr a => c.2 (.inr a))

theorem consExtension_mul (c d : RestCoordinates Ω m U p) :
    consExtension Ω m U p (coordinateMul c d) =
      coordinateMul (consExtension Ω m U p c) (consExtension Ω m U p d) := by
  apply Prod.ext
  · funext i
    rcases i with u | a
    · exact consPerm_mul _ _
    · rfl
  · funext i j
    rcases i with u | a
    · exact consNormalizers_mul (c.2 (.inl u)) (d.2 (.inl u)) (d.1 (.inl u)) j
    · rfl

theorem consExtension_injective : Function.Injective (consExtension Ω m U p) := by
  intro c d h
  apply Prod.ext
  · funext i
    rcases i with u | a
    · have h1 : consPerm (c.1 (.inl u)) = consPerm (d.1 (.inl u)) :=
        congrFun (congrArg Prod.fst h) (.inl u)
      apply Equiv.ext
      intro k
      have h2 := Equiv.congr_fun h1 k.succ
      rw [consPerm_succ, consPerm_succ] at h2
      exact Fin.succ_injective _ h2
    · exact congrFun (congrArg Prod.fst h) (.inr a)
  · funext i k
    rcases i with u | a
    · have h1 : consNormalizers (c.2 (.inl u)) = consNormalizers (d.2 (.inl u)) :=
        congrFun (congrArg Prod.snd h) (.inl u)
      have h2 := congrFun h1 k.succ
      rwa [consNormalizers_succ, consNormalizers_succ] at h2
    · exact congrFun (congrFun (congrArg Prod.snd h) (.inr a)) k

/-- The rest symmetries as symmetries of the binary profile with one more pair. -/
def consHom : RestSymmetries Ω m U p →* RestSymmetries Ω m U (p + 1) :=
  symmetriesHom (consExtension Ω m U p) (consExtension_mul Ω m U p)

theorem consHom_injective : Function.Injective (consHom Ω m U p) :=
  symmetriesHom_injective _ _ (consExtension_injective Ω m U p)

theorem card_consSymmetries_div :
    (Nat.card (RestSymmetries Ω m U (p + 1)) : ℝ) / Nat.card (RestSymmetries Ω m U p) =
      2 * ((p : ℝ) + 1) := by
  rw [card_restSymmetries, card_restSymmetries]
  have hE : (RepeatedMarkerMergedProfile.exteriorDenominator Ω m U : ℝ) ≠ 0 := by
    exact_mod_cast (exteriorDenominator_pos Ω m U).ne'
  have hp : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

/-! ### The odd profile -/

/-- The coordinates of the odd profile. -/
abbrev OddCoordinates :=
  OrbitProfileCoordinates (OddPoints Ω) (OddMultiplicity m p) (OddAction Ω U)

/-- The symmetries of the odd profile. -/
abbrev OddSymmetries :=
  orbitProfileSymmetries (OddPoints Ω) (OddMultiplicity m p) (OddAction Ω U)

/-- Rest coordinates, extended by the identity on the marker. -/
def oddExtension (c : RestCoordinates Ω m U p) : OddCoordinates Ω m U p :=
  (fun i ↦ match i with
    | .inl _ => 1
    | .inr b => c.1 b,
   fun i ↦ match i with
    | .inl _ => fun _ ↦ 1
    | .inr b => c.2 b)

theorem oddExtension_mul (c d : RestCoordinates Ω m U p) :
    oddExtension Ω m U p (coordinateMul c d) =
      coordinateMul (oddExtension Ω m U p c) (oddExtension Ω m U p d) := by
  apply Prod.ext
  · funext i
    rcases i with _ | b
    · exact (mul_one _).symm
    · rfl
  · funext i j
    rcases i with _ | b
    · exact (mul_one _).symm
    · rfl

/-- The rest symmetries as symmetries of the odd profile. -/
def oddHom : RestSymmetries Ω m U p →* OddSymmetries Ω m U p :=
  symmetriesHom (oddExtension Ω m U p) (oddExtension_mul Ω m U p)

/-! ### The contraction commutes with the rest symmetries -/

/-- The contraction of the marker, as a homomorphism of product groups. -/
def contractionHom :
    OrbitProfileProductGroup (OddMultiplicity m p) (OddAction Ω U) →*
      OrbitProfileProductGroup (RepeatedMarkerMergedProfile.multiplicity m (p + 1))
        (BaseAction Ω U) :=
  (binaryProductEquiv Ω m U p).toMonoidHom.comp
    ((oddMarkerContraction (D := BaseOriginal Ω m U p)).comp
      (oddProductEquiv Ω m U p).toMonoidHom)

theorem modelEquiv_val (hU : ∀ a, IsPGroup 2 (U a)) (K : OddModel Ω m U p) :
    (modelEquiv Ω m U p hU K).1 = productModelMap (contractionHom Ω m U p) K.1 := by
  have h : (modelEquiv Ω m U p hU K).1 =
      ((((K.1.comap (orbitProfileProductAction (OddMultiplicity m p) (OddAction Ω U))).map
        (oddProductEquiv Ω m U p).toMonoidHom).map
          (oddMarkerContraction (D := BaseOriginal Ω m U p))).map
            (binaryProductEquiv Ω m U p).toMonoidHom).map
        (orbitProfileProductAction (RepeatedMarkerMergedProfile.multiplicity m (p + 1))
          (BaseAction Ω U)) := rfl
  rw [h]
  unfold productModelMap contractionHom
  simp only [Subgroup.map_map]

theorem contractionHom_conj (c : RestCoordinates Ω m U p)
    (y : OrbitProfileProductGroup (OddMultiplicity m p) (OddAction Ω U)) :
    contractionHom Ω m U p (profileProductConj (oddExtension Ω m U p c) y) =
      profileProductConj (consExtension Ω m U p c) (contractionHom Ω m U p y) := by
  funext i
  rcases i with u | a
  · cases u
    funext j
    revert j
    refine Fin.cases (n := p) ?_ (fun k ↦ ?_)
    · rfl
    · rfl
  · rfl

/-- The contraction commutes with the rest symmetries. -/
theorem modelEquiv_smul (hU : ∀ a, IsPGroup 2 (U a)) (a : RestSymmetries Ω m U p)
    (K : OddModel Ω m U p) :
    modelEquiv Ω m U p hU
        (@HSMul.hSMul _ _ _ (@instHSMul _ _ (fullModelAction (oddHom Ω m U p)).toSMul) a K) =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ (fullModelAction (consHom Ω m U p)).toSMul) a
        (modelEquiv Ω m U p hU K) := by
  apply Subtype.ext
  rw [modelEquiv_val, fullModelAction_smul_val, fullModelAction_smul_val, modelEquiv_val]
  exact productModelMap_relabel _ _ _ (contractionHom_conj Ω m U p _)
    (orbitProfileFull_le_product_range K.2)

/-- The orbit sum of `|K|^s` over the odd models under the rest symmetries is at most
`3^s · 2(p+1)` times the orbit sum over the binary models under all their symmetries. -/
theorem orbitSum_odd_le (hU : ∀ a, IsPGroup 2 (U a)) (s : ℕ) :
    @orbitSum (RestSymmetries Ω m U p) _ _ (fullModelAction (oddHom Ω m U p))
        (fun K : OddModel Ω m U p ↦ (Nat.card K.1 : ℝ) ^ s) ≤
      (3 : ℝ) ^ s * (2 * ((p : ℝ) + 1)) *
        @orbitSum (RestSymmetries Ω m U (p + 1)) _ _
          (orbitProfileSymmetriesAction (orbitProfileFull_family_natural _ _))
          (fun K : BinaryModel Ω m U p ↦ (Nat.card K.1 : ℝ) ^ s) := by
  letI iO := fullModelAction (oddHom Ω m U p)
  letI iB := fullModelAction (consHom Ω m U p)
  haveI := finite_subgroup_perm (X := OrbitProfilePoints (OddPoints Ω) (OddMultiplicity m p))
  haveI := finite_subgroup_perm (X := RepeatedMarkerMergedProfile.ModelPoints Ω m (p + 1))
  have hcard : (fun K : OddModel Ω m U p ↦ (Nat.card K.1 : ℝ) ^ s) =
      fun K ↦ (3 : ℝ) ^ s * (Nat.card (modelEquiv Ω m U p hU K).1 : ℝ) ^ s := by
    funext K
    rw [OddMarkerOrderIncidence.card_modelEquiv Ω m U p hU K]
    push_cast
    ring
  have h1 := orbitSum_le_of_orbit_injective (A := RestSymmetries Ω m U p)
    (A' := RestSymmetries Ω m U p) (modelEquiv Ω m U p hU)
    (fun a K ↦ by
      rw [modelEquiv_smul]
      exact mem_orbit _ a)
    (fun K K' h ↦ by
      obtain ⟨a, ha⟩ := mem_orbit_iff.mp h
      rw [← modelEquiv_smul] at ha
      exact mem_orbit_iff.mpr ⟨a, (modelEquiv Ω m U p hU).injective ha⟩)
    (w' := fun K : BinaryModel Ω m U p ↦ (Nat.card K.1 : ℝ) ^ s)
    (fun a K ↦ by
      change (Nat.card (relabelSubgroup _ K.1) : ℝ) ^ s = _
      rw [card_relabelSubgroup_eq])
    (fun K ↦ by positivity)
  have h2 := orbitSum_fullModel_le_index (consHom Ω m U p) (consHom_injective Ω m U p)
    (w := fun K : BinaryModel Ω m U p ↦ (Nat.card K.1 : ℝ) ^ s) (fun K ↦ by positivity)
  rw [card_consSymmetries_div] at h2
  rw [hcard, orbitSum_mul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)

/-! ### One exterior profile -/

/-- The odd family of one exterior profile on `X`. -/
abbrev oddClassFamily (X : Type) : Set (Subgroup (Equiv.Perm X)) :=
  fullClassFamily (OddMultiplicity m p) (OddAction Ω U) X

/-- The binary family with `q` pairs of one exterior profile on `X`. -/
abbrev binaryClassFamily (q : ℕ) (X : Type) : Set (Subgroup (Equiv.Perm X)) :=
  fullClassFamily (RepeatedMarkerMergedProfile.multiplicity m q)
    (RepeatedMarkerMergedProfile.action Ω U) X

/-- On one exterior profile, the odd family has class sum at most `3^s · 2(p+1)` times the class
sum of the binary family with one more pair. -/
theorem oddClassFamily_le (hU : ∀ a, IsPGroup 2 (U a))
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U) (hdegree : ∀ a, Fintype.card (Ω a) ≠ 2)
    {X Y : Type} [Finite X] [Finite Y]
    (c₀ : OrbitProfilePoints (OddPoints Ω) (OddMultiplicity m p) ≃ X)
    (e : RepeatedMarkerMergedProfile.ModelPoints Ω m (p + 1) ≃ Y) (s : ℕ) :
    familyClassSum s (oddClassFamily Ω m U p X) ≤
      (3 : ℝ) ^ s * (2 * ((p : ℝ) + 1)) * familyClassSum s (binaryClassFamily Ω m U (p + 1) Y) := by
  refine (fullClassFamily_le_orbitSum _ _ (oddHom Ω m U p) c₀ s).trans
    ((orbitSum_odd_le Ω m U p hU s).trans ?_)
  exact mul_le_mul_of_nonneg_left
    (orbitSum_full_le_classSum _ _ (RepeatedMarkerMergedProfile.action_transitive Ω U htrans)
      (RepeatedMarkerMergedProfile.action_separated Ω U hsep hdegree) e s) (by positivity)

end OddMarkerClass

/-! ### The natural marker family -/

namespace OddMarkerClass

open OddMarkerPairIntrinsicIncidence

/-- The natural `S₃` marker family of degree `2N+1`, as a set. -/
def naturalClassFamily (N : ℕ) : Set (Subgroup (Equiv.Perm (Fin (2 * N + 1)))) :=
  Set.range (fun H : NaturalMarkerFamily N ↦ H.1)

/-- The noncritical binary subgroups of degree `2N`, as a set. -/
def noncriticalClassFamily (N : ℕ) : Set (Subgroup (Equiv.Perm (Fin (2 * N)))) :=
  {H | IsFixedPointFreeBinary H ∧ ¬ IsEvenCriticalSubgroup N H}

/-- The natural `S₃` marker family of degree `2N+1` has class sum at most `2N·3^s` times the
class sum of the noncritical binary subgroups of degree `2N`. -/
theorem natural_classSum_le (N s : ℕ) :
    familyClassSum s (naturalClassFamily N) ≤
      ((2 * N : ℕ) : ℝ) * (3 : ℝ) ^ s * familyClassSum s (noncriticalClassFamily N) := by
  have hU := OddMarkerOrderIncidence.exteriorAction_isPGroup N
  have htrans := BinaryFourPairProfileIncidence.ext_transitive
    (BinaryResidualOrbitMenu.points (2*N))
    (BinaryResidualOrbitMenu.action (2*N))
    (BinaryResidualOrbitMenu.action_transitive (2*N))
  have hsep := BinaryResidualOrbitMenu.e8_residual_separated (2*N)
  have hdegree := BinaryFourPairProfileIncidence.ext_degree_ne_two
    (BinaryResidualOrbitMenu.points (2*N))
    (BinaryResidualOrbitMenu.point_card_ne_two (2*N))
  let S := selector N
  let odd : S → Set (Subgroup (Equiv.Perm (Fin (2 * N + 1)))) := fun t ↦
    oddClassFamily (ExteriorPoints N) t.1.2 (ExteriorAction N) t.1.1 (Fin (2 * N + 1))
  let bin : S → Set (Subgroup (Equiv.Perm (Fin (2 * N)))) := fun t ↦
    binaryClassFamily (ExteriorPoints N) t.1.2 (ExteriorAction N) (t.1.1 + 1) (Fin (2 * N))
  have hcover : ∀ H ∈ naturalClassFamily N, ∃ t, H ∈ odd t := by
    rintro H ⟨H', rfl⟩
    obtain ⟨t, e, K, hK, hKH⟩ := H'.2
    exact ⟨t, e, K, hK, hKH⟩
  have h1 := familyClassSum_union_le s (naturalClassFamily N) odd hcover
  have h2 : ∀ t : S, familyClassSum s (odd t) ≤
      ((2 * N : ℕ) : ℝ) * (3 : ℝ) ^ s * familyClassSum s (bin t) := by
    intro t
    have hsz := selector_size N t.1 t.2
    have h := oddClassFamily_le (ExteriorPoints N) t.1.2 (ExteriorAction N) t.1.1 hU htrans hsep
      hdegree (OddMarkerPairProfileUnion.oddFinChart (ExteriorPoints N) t.1.2 t.1.1 (2 * N) hsz)
      (BinaryDuplicatePairProfileUnion.finChart (ExteriorPoints N) t.1.2 (t.1.1 + 1) (2 * N) hsz) s
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (familyClassSum_nonneg _ _))
    have hp : 2 * (t.1.1 + 1) ≤ 2 * N := by omega
    have hp' : (2 * ((t.1.1 : ℝ) + 1)) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast hp
    rw [mul_comm ((2 * N : ℕ) : ℝ)]
    exact mul_le_mul_of_nonneg_left hp' (by positivity)
  have hsub : ∀ t : S, bin t ⊆ noncriticalClassFamily N := by
    rintro t H ⟨e, K, hK, hKH⟩
    exact target_isNoncritical N ⟨H, t, e, K, hK, hKH⟩
  have hinj : Function.Injective (fun z : (Σ t : S, bin t) ↦ z.2.1) := by
    let g : (Σ t : S, bin t) → (Σ t : S, BinaryDuplicatePairProfileUnion.PhysicalOn
        (ExteriorPoints N) (ExteriorAction N) t.1.2 (t.1.1 + 1) (Fin (2 * N))) :=
      fun z ↦ ⟨z.1, z.2.1, z.2.2⟩
    have hg : Function.Injective g := by
      rintro ⟨t, H, hH⟩ ⟨t', H', hH'⟩ h
      simp only [g, Sigma.mk.inj_iff] at h
      obtain ⟨rfl, h2⟩ := h
      simp only [heq_eq_eq] at h2
      have h3 : H = H' := congrArg (fun x : BinaryDuplicatePairProfileUnion.PhysicalOn
        (ExteriorPoints N) (ExteriorAction N) t.1.2 (t.1.1 + 1) (Fin (2 * N)) ↦ x.1) h2
      subst h3
      rfl
    intro z z' h
    apply hg
    apply (BinaryDuplicatePairProfileUnion.selectedSigmaEquiv (ExteriorPoints N)
      (ExteriorAction N) 1 (2 * N) S htrans hsep hdegree).injective
    exact Subtype.ext h
  have h3 := sum_familyClassSum_le_of_subset s bin (noncriticalClassFamily N) hsub hinj
  calc
    _ ≤ ∑ t, familyClassSum s (odd t) := h1
    _ ≤ ∑ t, ((2 * N : ℕ) : ℝ) * (3 : ℝ) ^ s * familyClassSum s (bin t) :=
      Finset.sum_le_sum fun t _ ↦ h2 t
    _ = ((2 * N : ℕ) : ℝ) * (3 : ℝ) ^ s * ∑ t, familyClassSum s (bin t) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

end OddMarkerClass

end SymmetricSubgroupAsymptotics

end
