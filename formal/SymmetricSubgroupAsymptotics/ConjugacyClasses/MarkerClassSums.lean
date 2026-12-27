module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.MarkerClassCollapse
public import SymmetricSubgroupAsymptotics.Markers.RepeatedMarkerPositiveFamily

@[expose] public section

/-!
# Class sums of the positive-defect marker family

The class form of `MarkerAggregateOrderSum.family_orderSum_le` and of the support sum in
`RepeatedMarkerPositiveFamily`. A complete marker profile on a set `X` is a family of subgroups
closed under relabelling. Its class sum is at most the orbit sum of `|K|^s` over its full models
under the rest symmetries (`sourceClassFamily_le_orbitSum`, class pointing). The merged orbit sums
of `MarkerClass.orbitSum_source_le` are class sums of the merged physical families
(`orbitSum_merged_le_classSum`, since two full models are conjugate only through a profile
symmetry), and these families are disjoint over the exterior profiles, so at fixed width they
cost one class moment (`sum_mergedClassFamily_le`). The ownership predicate of the positive
family is dropped by monotonicity (`positiveClassFamily_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

open MulAction OrderMoments

/-- The class sums of families with pairwise distinct members add up to at most the class sum of
all subgroups. -/
theorem sum_familyClassSum_le {X : Type*} [Finite X] (s : ℕ) {τ : Type*} [Fintype τ]
    (F : τ → Set (Subgroup (Equiv.Perm X)))
    (hinj : Function.Injective (fun z : (Σ t, F t) ↦ z.2.1)) :
    ∑ t, familyClassSum s (F t) ≤ ∑ᶠ H : Subgroup (Equiv.Perm X), classTerm s H := by
  haveI := finite_subgroup_perm (X := X)
  have h := finsum_le_of_injective hinj (v := fun z : (Σ t, F t) ↦ classTerm s z.2.1)
    (fun H ↦ classTerm_nonneg s H) (fun _ ↦ le_rfl)
  rw [finsum_sigma_eq, finsum_eq_sum_of_fintype] at h
  exact h

namespace MarkerClass

variable {α : Type} [Fintype α] (Ω : α → Type) [∀ a, Fintype (Ω a)] [∀ a, Nonempty (Ω a)]
  (U : ∀ a, Subgroup (Equiv.Perm (Ω a)))

/-! ### The merged families -/

/-- The merged physical family with `q` new pairs over the exterior profile `t`, as a set. -/
def mergedClassFamily (q d : ℕ) (t : RepeatedMarkerMergedProfileSum.Profile (α := α)) :
    Set (Subgroup (Equiv.Perm (Fin d))) :=
  {H | ∃ e : OrbitProfilePoints (RepeatedMarkerMergedProfile.points Ω)
      (RepeatedMarkerMergedProfileSum.mergedMultiplicity q t) ≃ Fin d,
    ∃ K, OrbitProfileReindexedProduct.modelPredicate
      (RepeatedMarkerMergedProfileSum.mergedMultiplicity q t)
      (RepeatedMarkerMergedProfile.action Ω U) (fun _ ↦ True) K ∧ relabelSubgroup e K = H}

/-- At fixed width the merged families over distinct exterior profiles are disjoint, so they cost
one class moment. -/
theorem sum_mergedClassFamily_le (q d : ℕ)
    (S : Finset (RepeatedMarkerMergedProfileSum.Profile (α := α)))
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (hdegree : ∀ a, Fintype.card (Ω a) ≠ 2) (s : ℕ) :
    ∑ t : S, familyClassSum s (mergedClassFamily Ω U q d t.1) ≤ classMoment s d := by
  have hinj : Function.Injective
      (fun z : (Σ t : S, mergedClassFamily Ω U q d t.1) ↦ z.2.1) := fun a b h ↦
    (RepeatedMarkerMergedProfileSum.profileEmbedding Ω U q d S htrans hsep hdegree).injective h
  exact sum_familyClassSum_le s (fun t : S ↦ mergedClassFamily Ω U q d t.1) hinj

/-- The orbit sum over the merged full models is the class sum of the merged physical family:
two relabelled full models are conjugate only through a profile symmetry. -/
theorem orbitSum_merged_le_classSum (q : ℕ) (t : RepeatedMarkerMergedProfileSum.Profile (α := α))
    {d : ℕ} (e : OrbitProfilePoints (RepeatedMarkerMergedProfile.points Ω)
      (RepeatedMarkerMergedProfile.multiplicity t.2 (q + t.1)) ≃ Fin d)
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (hdegree : ∀ a, Fintype.card (Ω a) ≠ 2) (s : ℕ) :
    @orbitSum (RestSymmetries Ω t.2 U (q + t.1)) _ _
        (orbitProfileSymmetriesAction (orbitProfileFull_family_natural _ _))
        (fun K : MergedModels Ω t.2 U q t.1 ↦ (Nat.card K.1 : ℝ) ^ s) ≤
      familyClassSum s (mergedClassFamily Ω U q d t) := by
  let F := mergedClassFamily Ω U q d t
  have hP : ∀ (σ : Equiv.Perm (Fin d)) H, H ∈ F → relabelSubgroup σ H ∈ F := by
    rintro σ H ⟨e', K, hK, rfl⟩
    exact ⟨e'.trans σ, K, hK, (relabelSubgroup_trans e' σ K).symm⟩
  letI := orbitProfileSymmetriesAction (orbitProfileFull_family_natural
    (RepeatedMarkerMergedProfile.multiplicity t.2 (q + t.1)) (RepeatedMarkerMergedProfile.action Ω U))
  letI := relabelFamilyAction (· ∈ F) hP
  haveI := finite_subgroup_perm (X := Fin d)
  haveI := finite_subgroup_perm (X := OrbitProfilePoints (RepeatedMarkerMergedProfile.points Ω)
    (RepeatedMarkerMergedProfile.multiplicity t.2 (q + t.1)))
  let φ : MergedModels Ω t.2 U q t.1 → {H // H ∈ F} :=
    fun K ↦ ⟨relabelSubgroup e K.1, e, K.1, ⟨K.2, trivial⟩, rfl⟩
  have hf : ∀ (a : RestSymmetries Ω t.2 U (q + t.1)) K,
      φ (a • K) ∈ orbit (Equiv.Perm (Fin d)) (φ K) := by
    intro a K
    refine mem_orbit_iff.mpr ⟨e.symm.trans (a.1.trans e), Subtype.ext ?_⟩
    change relabelSubgroup (e.symm.trans (a.1.trans e)) (relabelSubgroup e K.1) =
      relabelSubgroup e (relabelSubgroup a.1 K.1)
    have e2 : e.trans (e.symm.trans (a.1.trans e)) = a.1.trans e := by
      ext x
      simp
    rw [relabelSubgroup_trans e (e.symm.trans (a.1.trans e)) K.1,
      relabelSubgroup_trans a.1 e K.1, e2]
  have hinj : ∀ K K', φ K ∈ orbit (Equiv.Perm (Fin d)) (φ K') →
      K ∈ orbit (RestSymmetries Ω t.2 U (q + t.1)) K' := by
    intro K K' h
    obtain ⟨σ, hσ⟩ := mem_orbit_iff.mp h
    have hσ' := congrArg Subtype.val hσ
    change relabelSubgroup σ (relabelSubgroup e K'.1) = relabelSubgroup e K.1 at hσ'
    obtain ⟨w, hw⟩ := (orbitProfileClassMap_eq_iff
      (P := fun K ↦ OrbitProfileFull (m := RepeatedMarkerMergedProfile.multiplicity t.2 (q + t.1))
        (RepeatedMarkerMergedProfile.action Ω U) 1 K) (fun _ h ↦ h)
      (RepeatedMarkerMergedProfile.action_transitive Ω U htrans)
      (RepeatedMarkerMergedProfile.action_separated Ω U hsep hdegree) e K K').mp
      ((subgroupConjClass_eq_iff (relabelSubgroup e K.1) (relabelSubgroup e K'.1)).mpr ⟨σ, hσ'⟩)
    exact mem_orbit_iff.mpr ⟨w, Subtype.ext hw⟩
  have h := orbitSum_le_of_orbit_injective φ hf hinj
    (w' := fun H : {H // H ∈ F} ↦ (Nat.card H.1 : ℝ) ^ s)
    (fun σ H ↦ by
      change (Nat.card (relabelSubgroup σ H.1) : ℝ) ^ s = _
      rw [card_relabelSubgroup_eq])
    (fun H ↦ by positivity)
  have hfun : (fun K : MergedModels Ω t.2 U q t.1 ↦ (Nat.card K.1 : ℝ) ^ s) =
      fun K ↦ (Nat.card (φ K).1 : ℝ) ^ s := by
    funext K
    change _ = (Nat.card (relabelSubgroup e K.1) : ℝ) ^ s
    rw [card_relabelSubgroup_eq]
  rw [hfun]
  exact h.trans_eq (familyClassSum_eq_orbitSum s (· ∈ F) hP).symm

/-! ### The complete families -/

/-- The physical family of a complete marker profile on `X`, as a set. -/
def sourceClassFamily (t : RepeatedMarkerMergedProfileSum.Profile (α := α)) (g f : ℕ) (X : Type) :
    Set (Subgroup (Equiv.Perm X)) :=
  {H | ∃ c : RepeatedMarkerCompleteProfile.ModelPoints Ω t.2 t.1 g f ≃ X,
    OrbitProfileFullOn (RepeatedMarkerCompleteProfile.action Ω U) c H}

/-- Class pointing for a complete marker profile: its class sum is at most the orbit sum of
`|K|^s` over its full models under the rest symmetries. -/
theorem sourceClassFamily_le_orbitSum (t : RepeatedMarkerMergedProfileSum.Profile (α := α))
    (g f : ℕ) {X : Type} [Finite X]
    (c₀ : RepeatedMarkerCompleteProfile.ModelPoints Ω t.2 t.1 g f ≃ X) (s : ℕ) :
    familyClassSum s (sourceClassFamily Ω U t g f X) ≤
      @orbitSum (RestSymmetries Ω t.2 U t.1) _ _ (sourceAction Ω t.2 U t.1 g f)
        (fun K : SourceModels Ω t.2 U t.1 g f ↦ (Nat.card K.1 : ℝ) ^ s) := by
  letI := sourceAction Ω t.2 U t.1 g f
  haveI := finite_subgroup_perm (X := OrbitProfilePoints (RepeatedMarkerCompleteProfile.points Ω)
    (RepeatedMarkerCompleteProfile.multiplicity t.2 t.1 g f))
  have hP : ∀ (σ : Equiv.Perm X) H, H ∈ sourceClassFamily Ω U t g f X →
      relabelSubgroup σ H ∈ sourceClassFamily Ω U t g f X := by
    rintro σ H ⟨c, hc⟩
    exact ⟨c.trans σ, hc.relabel σ⟩
  refine familyClassSum_le_orbitSum s (· ∈ sourceClassFamily Ω U t g f X) hP
    (fun K : SourceModels Ω t.2 U t.1 g f ↦ relabelSubgroup c₀ K.1)
    (fun K ↦ ⟨_, ((orbitProfileFullOn_iff _ _ _).mpr K.2).relabel c₀⟩) ?_ ?_ ?_
    (fun _ ↦ by positivity) ?_
  · rintro H ⟨c, hc⟩
    have hh := hc.relabel c.symm
    rw [Equiv.self_trans_symm] at hh
    refine ⟨⟨relabelSubgroup c.symm H, (orbitProfileFullOn_iff _ _ _).mp hh⟩, c₀.symm.trans c, ?_⟩
    change relabelSubgroup (c₀.symm.trans c) (relabelSubgroup c₀ (relabelSubgroup c.symm H)) = H
    have e1 : c₀.trans (c₀.symm.trans c) = c := by
      ext x
      simp
    rw [relabelSubgroup_trans c₀ (c₀.symm.trans c), e1]
    exact relabelSubgroup_symm c.symm H
  · intro a K
    refine ⟨c₀.symm.trans ((sourceHom Ω t.2 U t.1 g f a).1.trans c₀), ?_⟩
    change relabelSubgroup c₀ (relabelSubgroup (sourceHom Ω t.2 U t.1 g f a).1 K.1) =
      relabelSubgroup (c₀.symm.trans ((sourceHom Ω t.2 U t.1 g f a).1.trans c₀))
        (relabelSubgroup c₀ K.1)
    have e2 : c₀.trans (c₀.symm.trans ((sourceHom Ω t.2 U t.1 g f a).1.trans c₀)) =
        (sourceHom Ω t.2 U t.1 g f a).1.trans c₀ := by
      ext x
      simp
    rw [relabelSubgroup_trans (sourceHom Ω t.2 U t.1 g f a).1 c₀ K.1,
      relabelSubgroup_trans c₀ (c₀.symm.trans ((sourceHom Ω t.2 U t.1 g f a).1.trans c₀)) K.1, e2]
  · intro a K
    change (Nat.card (relabelSubgroup (sourceHom Ω t.2 U t.1 g f a).1 K.1) : ℝ) ^ s = _
    rw [card_relabelSubgroup_eq]
  · intro K
    change (Nat.card (relabelSubgroup c₀ K.1) : ℝ) ^ s ≤ _
    rw [card_relabelSubgroup_eq]

theorem allocationSum_nonneg (g q : ℕ) :
    (0 : ℝ) ≤ (RepeatedMarkerPresentationSum.allocationSum (ι := Fin g) q : ℝ) := by
  have h : (0 : ℚ) ≤ RepeatedMarkerPresentationSum.allocationSum (ι := Fin g) q :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  exact_mod_cast h

/-- One support: the complete profiles over all exterior profiles cost, at each width `q`,
`3^{sg}` times `allocationSum q`, `2^q (r+q)_q` and one class moment of degree `2(r+q)`. -/
theorem sum_sourceClassFamily_le (r g f : ℕ) {X : Type} [Finite X]
    (chart : Fin (RepeatedMarkerAggregateProfile.totalDegree r g f) ≃ X)
    (hU : ∀ a, IsPGroup 2 (U a))
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (hdegree : ∀ a, Fintype.card (Ω a) ≠ 2) (s : ℕ) :
    ∑ t : RepeatedMarkerPositiveParameters.profiles Ω r,
        familyClassSum s (sourceClassFamily Ω U t.1 g f X) ≤
      ((3 : ℝ) ^ g) ^ s * ∑ q : RepeatedMarkerPresentationSum.Width (ι := Fin g),
        (RepeatedMarkerPresentationSum.allocationSum (ι := Fin g) q.1 : ℝ) *
          ((2 : ℝ) ^ q.1 * ((r + q.1).descFactorial q.1 : ℝ) *
            classMoment s (RepeatedMarkerAggregateProfile.targetDegree r q.1)) := by
  have hstep : ∀ t : RepeatedMarkerPositiveParameters.profiles Ω r,
      familyClassSum s (sourceClassFamily Ω U t.1 g f X) ≤
        ((3 : ℝ) ^ g) ^ s * ∑ q : RepeatedMarkerPresentationSum.Width (ι := Fin g),
          (RepeatedMarkerPresentationSum.allocationSum (ι := Fin g) q.1 : ℝ) *
            ((2 : ℝ) ^ q.1 * ((r + q.1).descFactorial q.1 : ℝ) *
              familyClassSum s (mergedClassFamily Ω U q.1
                (RepeatedMarkerAggregateProfile.targetDegree r q.1) t.1)) := by
    intro t
    have ht := RepeatedMarkerPositiveParameters.profiles_size Ω r t.1 t.2
    refine (sourceClassFamily_le_orbitSum Ω U t.1 g f
      ((RepeatedMarkerAggregateProfile.sourceChart Ω r g f t.1 ht).trans chart) s).trans ?_
    refine (orbitSum_source_le Ω t.1.2 U t.1.1 g f hU s).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro q _
    apply mul_le_mul_of_nonneg_left _ (allocationSum_nonneg g q.1)
    have hratio := MarkerMergedFactorial.ratio_le_descFactorial_real t.1.1 q.1 (r + q.1)
      (by omega)
    rw [Nat.add_comm t.1.1 q.1] at hratio
    have hO := orbitSum_merged_le_classSum Ω U q.1 t.1
      (RepeatedMarkerAggregateProfile.targetChart Ω r q.1 t.1 ht) htrans hsep hdegree s
    have hOnn : (0 : ℝ) ≤ @orbitSum (RestSymmetries Ω t.1.2 U (q.1 + t.1.1)) _ _
        (orbitProfileSymmetriesAction (orbitProfileFull_family_natural _ _))
        (fun K : MergedModels Ω t.1.2 U q.1 t.1.1 ↦ (Nat.card K.1 : ℝ) ^ s) := by
      letI := orbitProfileSymmetriesAction (orbitProfileFull_family_natural
        (RepeatedMarkerMergedProfile.multiplicity t.1.2 (q.1 + t.1.1))
        (RepeatedMarkerMergedProfile.action Ω U))
      exact orbitSum_nonneg fun _ ↦ by positivity
    calc
      (2 : ℝ) ^ q.1 * ((q.1 + t.1.1).factorial : ℝ) / (t.1.1.factorial : ℝ) *
          @orbitSum (RestSymmetries Ω t.1.2 U (q.1 + t.1.1)) _ _
            (orbitProfileSymmetriesAction (orbitProfileFull_family_natural _ _))
            (fun K : MergedModels Ω t.1.2 U q.1 t.1.1 ↦ (Nat.card K.1 : ℝ) ^ s) =
          (2 : ℝ) ^ q.1 * (((q.1 + t.1.1).factorial : ℝ) / (t.1.1.factorial : ℝ)) *
            @orbitSum (RestSymmetries Ω t.1.2 U (q.1 + t.1.1)) _ _
              (orbitProfileSymmetriesAction (orbitProfileFull_family_natural _ _))
              (fun K : MergedModels Ω t.1.2 U q.1 t.1.1 ↦ (Nat.card K.1 : ℝ) ^ s) := by
        ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hratio (by positivity)) hO hOnn
          (by positivity)
  calc
    _ ≤ ∑ t : RepeatedMarkerPositiveParameters.profiles Ω r, ((3 : ℝ) ^ g) ^ s *
        ∑ q : RepeatedMarkerPresentationSum.Width (ι := Fin g),
          (RepeatedMarkerPresentationSum.allocationSum (ι := Fin g) q.1 : ℝ) *
            ((2 : ℝ) ^ q.1 * ((r + q.1).descFactorial q.1 : ℝ) *
              familyClassSum s (mergedClassFamily Ω U q.1
                (RepeatedMarkerAggregateProfile.targetDegree r q.1) t.1)) :=
      Finset.sum_le_sum fun t _ ↦ hstep t
    _ = ((3 : ℝ) ^ g) ^ s * ∑ q : RepeatedMarkerPresentationSum.Width (ι := Fin g),
        (RepeatedMarkerPresentationSum.allocationSum (ι := Fin g) q.1 : ℝ) *
          ((2 : ℝ) ^ q.1 * ((r + q.1).descFactorial q.1 : ℝ) *
            ∑ t : RepeatedMarkerPositiveParameters.profiles Ω r,
              familyClassSum s (mergedClassFamily Ω U q.1
                (RepeatedMarkerAggregateProfile.targetDegree r q.1) t.1)) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum fun q _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sum_mergedClassFamily_le Ω U q.1 _ _ htrans hsep hdegree s) (by positivity))
        (allocationSum_nonneg g q.1)

/-! ### The positive-defect family -/

/-- The positive-defect marker family on `Fin (2N+ε)`, as a set. -/
def positiveClassFamily (N ε : ℕ) (P : Subgroup (Equiv.Perm (Fin (2 * N + ε))) → Prop) :
    Set (Subgroup (Equiv.Perm (Fin (2 * N + ε)))) :=
  {H | ∃ σ : RepeatedMarkerPositiveParameters.Support N ε,
    ∃ K : RepeatedMarkerPositiveFamily.LocalFamily Ω U P σ,
      relabelSubgroup (RepeatedMarkerPositiveFamily.supportChart σ) K.1 = H}

/-- The class sum of the positive-defect marker family, with its ownership predicate dropped: one
class moment of degree `2(r+q)` for each support and width. -/
theorem positiveClassFamily_le (N ε : ℕ) (P : Subgroup (Equiv.Perm (Fin (2 * N + ε))) → Prop)
    (hU : ∀ a, IsPGroup 2 (U a))
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (hdegree : ∀ a, Fintype.card (Ω a) ≠ 2) (s : ℕ) :
    familyClassSum s (positiveClassFamily Ω U N ε P) ≤
      ∑ σ : RepeatedMarkerPositiveParameters.Support N ε, ((3 : ℝ) ^ σ.g) ^ s *
        ∑ q : RepeatedMarkerPresentationSum.Width (ι := Fin σ.g),
          (RepeatedMarkerPresentationSum.allocationSum (ι := Fin σ.g) q.1 : ℝ) *
            ((2 : ℝ) ^ q.1 * ((σ.r + q.1).descFactorial q.1 : ℝ) *
              classMoment s (RepeatedMarkerAggregateProfile.targetDegree σ.r q.1)) := by
  have hcover : ∀ H ∈ positiveClassFamily Ω U N ε P,
      ∃ i : (Σ σ : RepeatedMarkerPositiveParameters.Support N ε,
        RepeatedMarkerPositiveParameters.profiles Ω σ.r),
        H ∈ sourceClassFamily Ω U i.2.1 i.1.g i.1.f (Fin (2 * N + ε)) := by
    rintro H ⟨σ, K, hKH⟩
    obtain ⟨t, L, hLK⟩ := K.2
    obtain ⟨c, hc⟩ := L.1.2
    refine ⟨⟨σ, t⟩, c.trans (RepeatedMarkerPositiveFamily.supportChart σ), ?_⟩
    have hgroup : relabelSubgroup (RepeatedMarkerPositiveFamily.supportChart σ) L.1.1 = H :=
      (congrArg (relabelSubgroup (RepeatedMarkerPositiveFamily.supportChart σ)) hLK).trans hKH
    rw [← hgroup]
    exact hc.relabel _
  refine (familyClassSum_union_le s _ _ hcover).trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  exact sum_sourceClassFamily_le Ω U σ.r σ.g σ.f (RepeatedMarkerPositiveFamily.supportChart σ)
    hU htrans hsep hdegree s

end MarkerClass

end SymmetricSubgroupAsymptotics

end
