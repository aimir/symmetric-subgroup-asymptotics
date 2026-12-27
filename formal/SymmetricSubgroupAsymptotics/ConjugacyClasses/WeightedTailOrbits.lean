module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.WeightedTailFibres
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.TailProfileClasses
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassInvariantSums
public import SymmetricSubgroupAsymptotics.OrderMoments.CriticalModelOrderSum

@[expose] public section

/-!
# Orbits of a mixed profile weighted by a power of their order

This file weights the orbit count of `TailProfileClasses` by `|K|^s`.

For a symmetry `c` with nonidentity linear map `ρ`, the invariant subspaces of `ρ × 1` on the
profile space times `A`, weighted by `2^{s dim}`, are at most `B t^{1/2} (t^{1/4})^q 2^{D'^2/4}`,
where `D' = R + dim A + s`, `B` is the rigidity base of `D'` and `t = 2^s B 2^{-D'/16}`
(`weightedTailInvariantSubspaces_le_support`). With the large relations this gives
`C' y^q`, where `C'` is the weighted rigidity constant and `y = t^{1/4} 2^{D/128}`
(`tailInvariant_pow_large_le`).

Over one tail subgroup `T`, the actual subgroups `J` invariant under the critical symmetries,
weighted by `|J|^s`, are at most `(|Z| |T|)^s` times the number of symmetries with identity
linear map times `tailProfileBound (R + s) c C k` (`weightedTailFibre_le`): the unweighted
bound at rank `R + s`.

A model subgroup has the order of its terminal subgroup (`card_decodeTerminal`). Weighted
Burnside over the symmetries fixing the tail (`sum_orbits_mul_le_sum`,
`sum_orbits_le_subgroup_orbits`) then bounds the orbits of a mixed profile weighted by `|K|^s`
by `w(p) (2^{k(p)} M)^s F tailProfileBound (R + s) c C k`, where `M` bounds the order of the
tail subgroups and `F` is their number (`weightedTailProfileOrbits_le`). The classes met by an
assembled profile family, weighted by the order of their subgroups, are at most the orbits
weighted in the same way (`sum_assembledOrbitProfileClasses_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics

open MulAction Module BinaryCarrierWord BinaryCarrierOccurrenceWord BinaryCarrierMixedProfile

attribute [local instance] Fintype.ofFinite

local instance weightedOrbitsSubgroupFinite {G : Type*} [Group G] [Finite G] :
    Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective

local instance weightedOrbitsFiniteLinearMaps {D F : Type*} [AddCommGroup D]
    [Module (ZMod 2) D] [AddCommGroup F] [Module (ZMod 2) F] [Finite D] [Finite F] :
    Finite (D →ₗ[ZMod 2] F) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

/-! ### Sums along maps and orbits -/

/-- A nonnegative sum along an injective map is at most the whole sum. -/
theorem sum_comp_le_of_injective {X Y : Type*} [Fintype X] [Fintype Y] (F : X → Y)
    (hF : Function.Injective F) (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) :
    ∑ x, w (F x) ≤ ∑ y, w y := by
  rw [← Finset.sum_image (f := w) (s := Finset.univ) (g := F) (Set.injOn_of_injective hF)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ ↦ hw y

/-- An invariant function takes the same value at a point and at the representative of its
orbit. -/
theorem orbit_out_invariant {G Y β : Type*} [Group G] [MulAction G Y] (c : Y → β)
    (hc : ∀ (g : G) (y : Y), c (g • y) = c y) (y : Y) :
    c (Quotient.mk (orbitRel G Y) y).out = c y := by
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp ((mem_orbit_out_iff (Quotient.mk (orbitRel G Y) y) y).mpr rfl)
  calc
    c (Quotient.mk (orbitRel G Y) y).out = c (g • (Quotient.mk (orbitRel G Y) y).out) :=
      (hc g _).symm
    _ = c y := by rw [hg]

/-- Weighted Burnside with a predicate containing the stabilizers: for a nonnegative invariant
function, its sum over the orbits times `|A|` is at most its sum over the pairs `(a, x)` with
`P a x`. -/
theorem sum_orbits_mul_le_sum {A X : Type*} [Group A] [MulAction A X] [Finite A] [Fintype X]
    (φ : X → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ : ∀ (a : A) (x : X), φ (a • x) = φ x)
    (P : A → X → Prop) (hP : ∀ x, ∀ a ∈ stabilizer A x, P a x) :
    (∑ᶠ q : orbitRel.Quotient A X, φ q.out) * Nat.card A ≤
      ∑ a : A, ∑ x : {x // P a x}, φ x.1 := by
  rw [sum_orbits_mul_card_eq_sum_stabilizer_mul φ hφ]
  calc
    ∑ x : X, (Nat.card (stabilizer A x) : ℝ) * φ x ≤
        ∑ x : X, ((Finset.univ.filter fun a ↦ P a x).card : ℝ) * φ x := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_right _ (hφ0 x)
      have h : Nat.card (stabilizer A x) ≤ (Finset.univ.filter fun a ↦ P a x).card := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact Nat.card_le_card_of_injective (fun a ↦ ⟨a.1, hP x a.1 a.2⟩)
          fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
      exact_mod_cast h
    _ = ∑ x : X, ∑ a : A, if P a x then φ x else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> simp
    _ = ∑ a : A, ∑ x : X, if P a x then φ x else 0 := Finset.sum_comm
    _ = ∑ a : A, ∑ x : {x // P a x}, φ x.1 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (fun x ↦ by simp) φ

/-- The representative of the class of a subgroup has its order. -/
theorem card_out_subgroupConjClass {X : Type*} (H : Subgroup (Equiv.Perm X)) :
    Nat.card (subgroupConjClass H).out = Nat.card H := by
  have h : subgroupConjClass (subgroupConjClass H).out = subgroupConjClass H :=
    Quotient.out_eq _
  obtain ⟨σ, hσ⟩ := (subgroupConjClass_eq_iff _ _).mp h
  rw [← hσ, card_relabelSubgroup_eq]

section SubgroupOrbits

variable {ι : Type*} {Ω : ι → Type*} {m : ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}
  {P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop}

/-- Weighted by the order of their representatives, the orbits of the profile symmetries are
at most the orbits of a subgroup. -/
theorem sum_orbits_le_subgroup_orbits (B : Subgroup (orbitProfileSymmetries Ω m U))
    (hnatural : OrbitProfileFamilyNatural Ω m U P) [Finite {K // P K}] (s : ℕ) :
    ∑ᶠ q : @orbitRel.Quotient (orbitProfileSymmetries Ω m U) {K // P K} _
        (orbitProfileSymmetriesAction hnatural), (Nat.card q.out.1 : ℝ) ^ s ≤
      ∑ᶠ q : @orbitRel.Quotient B {K // P K} _ (subgroupRelabelAction B hnatural),
        (Nat.card q.out.1 : ℝ) ^ s := by
  letI := orbitProfileSymmetriesAction hnatural
  letI := subgroupRelabelAction B hnatural
  haveI : Finite (orbitRel.Quotient B {K // P K}) := Quotient.finite _
  let φ : {K // P K} → ℝ := fun K ↦ (Nat.card K.1 : ℝ) ^ s
  have hφG : ∀ (g : orbitProfileSymmetries Ω m U) (K : {K // P K}), φ (g • K) = φ K := by
    intro g K
    show (Nat.card (relabelSubgroup (g : Equiv.Perm (OrbitProfilePoints Ω m)) K.1) : ℝ) ^ s = _
    rw [card_relabelSubgroup_eq]
  have hφB : ∀ (b : B) (K : {K // P K}), φ (b • K) = φ K := by
    intro b K
    show (Nat.card (relabelSubgroup ((b : orbitProfileSymmetries Ω m U) :
      Equiv.Perm (OrbitProfilePoints Ω m)) K.1) : ℝ) ^ s = _
    rw [card_relabelSubgroup_eq]
  let f : orbitRel.Quotient B {K // P K} →
      orbitRel.Quotient (orbitProfileSymmetries Ω m U) {K // P K} :=
    Quotient.map' id fun a b hab ↦ by
      have hab' : a ∈ orbit B b := hab
      obtain ⟨g, hg⟩ := hab'
      show a ∈ orbit (orbitProfileSymmetries Ω m U) b
      exact ⟨(g : orbitProfileSymmetries Ω m U), hg⟩
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact ⟨Quotient.mk'' x, rfl⟩
  refine OrderMoments.finsum_le_of_surjective hf (fun _ ↦ by positivity) fun q ↦ le_of_eq ?_
  induction q using Quotient.inductionOn' with
  | h x =>
    change φ (Quotient.mk (orbitRel (orbitProfileSymmetries Ω m U) {K // P K}) x).out =
      φ (Quotient.mk (orbitRel B {K // P K}) x).out
    rw [orbit_out_invariant φ hφG x, orbit_out_invariant φ hφB x]

/-- Weighted by the order of their subgroups, the classes met by an assembled profile family
are at most the orbits of the profile symmetries on its local family. -/
theorem sum_assembledOrbitProfileClasses_le {X : Type*} [Finite {K // P K}]
    (hnatural : OrbitProfileFamilyNatural Ω m U P) (s : ℕ) :
    ∑ᶠ c : assembledOrbitProfileClasses P X, (Nat.card c.1.out : ℝ) ^ s ≤
      ∑ᶠ q : @orbitRel.Quotient (orbitProfileSymmetries Ω m U) {K // P K} _
        (orbitProfileSymmetriesAction hnatural), (Nat.card q.out.1 : ℝ) ^ s := by
  letI := orbitProfileSymmetriesAction hnatural
  haveI : Finite (orbitRel.Quotient (orbitProfileSymmetries Ω m U) {K // P K}) :=
    Quotient.finite _
  let φ : {K // P K} → ℝ := fun K ↦ (Nat.card K.1 : ℝ) ^ s
  have hφG : ∀ (g : orbitProfileSymmetries Ω m U) (K : {K // P K}), φ (g • K) = φ K := by
    intro g K
    show (Nat.card (relabelSubgroup (g : Equiv.Perm (OrbitProfilePoints Ω m)) K.1) : ℝ) ^ s = _
    rw [card_relabelSubgroup_eq]
  rcases isEmpty_or_nonempty (OrbitProfilePoints Ω m ≃ X) with hX | hne
  · have : IsEmpty (assembledOrbitProfileClasses P X) :=
      ⟨fun ⟨_, ⟨_, e', _⟩, _⟩ ↦ hX.false e'⟩
    rw [finsum_of_isEmpty]
    exact finsum_nonneg fun _ ↦ by positivity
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
    have hf : Function.Surjective f := by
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
    refine OrderMoments.finsum_le_of_surjective hf (fun _ ↦ by positivity) fun q ↦ le_of_eq ?_
    induction q using Quotient.inductionOn' with
    | h K =>
      change (Nat.card (subgroupConjClass (relabelSubgroup e K.val)).out : ℝ) ^ s =
        φ (Quotient.mk (orbitRel (orbitProfileSymmetries Ω m U) {K // P K}) K).out
      rw [orbit_out_invariant φ hφG K, card_out_subgroupConjClass, card_relabelSubgroup_eq]

end SubgroupOrbits

/-! ### Weighted rigidity on the profile space times a binary space -/

section Rigidity

variable {ι : Type*} {Ω : ι → Type*} {m : ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}
  (Q : LocalBinaryQuotients U)
variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]

/-- For a symmetry with nonidentity linear map `ρ`, the invariant subspaces of `ρ × 1` on the
profile space times `A`, weighted by `2^{s dim}`, are at most
`B t^{1/2} (t^{1/4})^q 2^{D'^2/4}`, where `D' = R + dim A + s`, `B` is the rigidity base of
`D'`, `t = 2^s B 2^{-D'/16}` and `q` is the support of the symmetry. -/
theorem weightedTailInvariantSubspaces_le_support (hrank : ∀ i, 1 ≤ Q.rank i)
    (A : Type*) [AddCommGroup A] [Module (ZMod 2) A] [Finite A] (s : ℕ)
    (ht : weightedRigidityBase s (finrank (ZMod 2) (ProfileSpace m Q) + finrank (ZMod 2) A) ≤ 1)
    (c : OrbitProfileCoordinates Ω m U) (hc : profileLinear Q c ≠ LinearMap.id) :
    ∑ X : InvariantSubspaces ((profileLinear Q c).prodMap (LinearMap.id : A →ₗ[ZMod 2] A)),
        (2 : ℝ) ^ (s * finrank (ZMod 2) X.1) ≤
      rigidityBase (finrank (ZMod 2) (ProfileSpace m Q) + finrank (ZMod 2) A + s) *
        weightedRigidityBase s (finrank (ZMod 2) (ProfileSpace m Q) + finrank (ZMod 2) A) ^
          ((1 : ℝ) / 2) *
        (weightedRigidityBase s (finrank (ZMod 2) (ProfileSpace m Q) + finrank (ZMod 2) A) ^
          ((1 : ℝ) / 4)) ^ (profileSupport Q c).card *
        (2 : ℝ) ^ (((finrank (ZMod 2) (ProfileSpace m Q) + finrank (ZMod 2) A + s : ℕ) : ℝ) ^ 2 /
          4) := by
  classical
  haveI : FiniteDimensional (ZMod 2) A := Module.Finite.of_finite
  set R := finrank (ZMod 2) (ProfileSpace m Q)
  set d := finrank (ZMod 2) A
  set t := weightedRigidityBase s (R + d)
  have ht0 : 0 < t := weightedRigidityBase_pos s (R + d)
  set f := finrank (ZMod 2) (profileFixedSpace Q c)
  have hfR : f ≤ R := Submodule.finrank_le _
  have hr1 : 1 ≤ R - f := by
    by_contra h
    have hfeq : f = R := by omega
    apply hc
    have htop : profileFixedSpace Q c = ⊤ := Submodule.eq_top_of_finrank_eq hfeq
    apply LinearMap.ext
    intro v
    have hv : v ∈ profileFixedSpace Q c := htop ▸ Submodule.mem_top
    rw [LinearMap.id_apply]
    exact (mem_profileFixedSpace Q).mp hv
  have hsupp := card_profileSupport_le_two_mul_rank Q hrank c
  have hker := finrank_ker_prodMap_id_sub (A := A) (profileLinear Q c)
  have hinj : Function.Injective ((profileLinear Q c).prodMap (LinearMap.id : A →ₗ[ZMod 2] A)) := by
    rw [LinearMap.coe_prodMap]
    exact (profileLinear_injective Q c).prodMap Function.injective_id
  have hw := sum_invariantSubspaces_two_pow_le_rank (A := Fin s → ZMod 2)
    (V := ProfileSpace m Q × A) (R + d) (by rw [Module.finrank_prod]) _ hinj
  simp only [Module.finrank_fin_fun] at hw
  have hrf : R + d - finrank (ZMod 2) (LinearMap.ker
      ((profileLinear Q c).prodMap (LinearMap.id : A →ₗ[ZMod 2] A) - LinearMap.id)) = R - f := by
    rw [hker]
    change R + d - (f + d) = R - f
    omega
  rw [hrf] at hw
  refine le_trans (le_of_eq (Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
    fun _ _ ↦ rfl)) (hw.trans ?_)
  have htr : t ^ (R - f) ≤
      t ^ ((1 : ℝ) / 2) * (t ^ ((1 : ℝ) / 4)) ^ (profileSupport Q c).card := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le,
      ← Real.rpow_add ht0]
    apply Real.rpow_le_rpow_of_exponent_ge ht0 ht
    have h1 : (1 : ℝ) ≤ ((R - f : ℕ) : ℝ) := by exact_mod_cast hr1
    have h2 : ((profileSupport Q c).card : ℝ) ≤ 2 * ((R - f : ℕ) : ℝ) := by exact_mod_cast hsupp
    linarith
  have hB : 1 ≤ rigidityBase (R + d + s) := one_le_rigidityBase _
  have hD : (0 : ℝ) ≤ (2 : ℝ) ^ (((R + d + s : ℕ) : ℝ) ^ 2 / 4) := by positivity
  change rigidityBase (R + d + s) * t ^ (R - f) * (2 : ℝ) ^ (((R + d + s : ℕ) : ℝ) ^ 2 / 4) ≤ _
  calc
    rigidityBase (R + d + s) * t ^ (R - f) * (2 : ℝ) ^ (((R + d + s : ℕ) : ℝ) ^ 2 / 4) ≤
        rigidityBase (R + d + s) *
          (t ^ ((1 : ℝ) / 2) * (t ^ ((1 : ℝ) / 4)) ^ (profileSupport Q c).card) *
          (2 : ℝ) ^ (((R + d + s : ℕ) : ℝ) ^ 2 / 4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htr (by linarith)) hD
    _ = _ := by ring

end Rigidity

/-- Conjugate linear maps have equal weighted sums over their invariant subspaces. -/
theorem sum_invariantSubspaces_conj_two_pow {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] [Finite V] [Finite W]
    (e : V ≃ₗ[ZMod 2] W) (g : V →ₗ[ZMod 2] V) (s : ℕ) :
    ∑ X : InvariantSubspaces (e.toLinearMap ∘ₗ g ∘ₗ e.symm.toLinearMap),
        (2 : ℝ) ^ (s * finrank (ZMod 2) X.1) =
      ∑ X : InvariantSubspaces g, (2 : ℝ) ^ (s * finrank (ZMod 2) X.1) := by
  let E : InvariantSubspaces (e.toLinearMap ∘ₗ g ∘ₗ e.symm.toLinearMap) ≃ InvariantSubspaces g :=
    { toFun := fun S ↦ ⟨S.1.comap e.toLinearMap, by
        intro v hv
        rw [Submodule.mem_comap] at hv ⊢
        rw [Submodule.mem_comap]
        have h := S.2 hv
        rw [Submodule.mem_comap] at h
        simpa using h⟩
      invFun := fun S ↦ ⟨S.1.map e.toLinearMap, by
        intro w hw
        rw [Submodule.mem_comap]
        obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
        refine Submodule.mem_map.mpr ⟨g v, S.2 hv, ?_⟩
        simp⟩
      left_inv := fun S ↦ Subtype.ext (Submodule.map_comap_eq_of_surjective e.surjective S.1)
      right_inv := fun S ↦ Subtype.ext (Submodule.comap_map_eq_of_injective e.injective S.1) }
  refine Fintype.sum_equiv E _ _ fun S ↦ ?_
  have h := (LinearEquiv.ofSubmodules e (S.1.comap e.toLinearMap) S.1
    (Submodule.map_comap_eq_of_surjective e.surjective S.1)).finrank_eq
  show (2 : ℝ) ^ (s * finrank (ZMod 2) S.1) =
    (2 : ℝ) ^ (s * finrank (ZMod 2) (S.1.comap e.toLinearMap))
  rw [h]

/-! ### The large relations, weighted -/

/-- The base `t^{1/4} 2^{D/128}` of the large relations, with the weighted `t`. -/
def weightedLargeRelationBase (s D : ℕ) : ℝ :=
  weightedRigidityBase s D ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((D : ℝ) / 128)

theorem weightedLargeRelationBase_nonneg (s D : ℕ) : 0 ≤ weightedLargeRelationBase s D :=
  mul_nonneg (Real.rpow_nonneg (weightedRigidityBase_pos s D).le _)
    (Real.rpow_nonneg (by norm_num) _)

/-- The constant `2 B t^{1/2} 2^{(D+s)^2/4}/φ` of the large relations, with the weighted `t`
and `B` the rigidity base of `D + s`. -/
def weightedTailRigidityConstant (s D : ℕ) : ℝ :=
  2 * eulerProduct⁻¹ * rigidityBase (D + s) * weightedRigidityBase s D ^ ((1 : ℝ) / 2) *
    (2 : ℝ) ^ (((D + s : ℕ) : ℝ) ^ 2 / 4)

theorem weightedTailRigidityConstant_nonneg (s D : ℕ) : 0 ≤ weightedTailRigidityConstant s D := by
  have hφ : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr euler_positive.le
  have hB : 0 ≤ rigidityBase (D + s) := le_trans zero_le_one (one_le_rigidityBase _)
  have h1 : 0 ≤ weightedRigidityBase s D ^ ((1 : ℝ) / 2) :=
    Real.rpow_nonneg (weightedRigidityBase_pos s D).le _
  have h2 : 0 ≤ (2 : ℝ) ^ (((D + s : ℕ) : ℝ) ^ 2 / 4) := Real.rpow_nonneg (by norm_num) _
  unfold weightedTailRigidityConstant
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hφ) hB) h1) h2

/-- The weighted rigidity constant is at most the rigidity bound of every `n > D + s`. -/
theorem weightedTailRigidityConstant_le {s D n : ℕ} (hD : D + s + 1 ≤ n)
    (ht : weightedRigidityBase s D ≤ 1) : weightedTailRigidityConstant s D ≤ tailRigidityBound n := by
  have hφ : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr euler_positive.le
  have hB0 : 0 ≤ rigidityBase (D + s) := le_trans zero_le_one (one_le_rigidityBase _)
  have hBn0 : 0 ≤ rigidityBase n := le_trans zero_le_one (one_le_rigidityBase _)
  have ht0 := weightedRigidityBase_pos s D
  have hsqrt : weightedRigidityBase s D ^ ((1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one ht0.le ht (by norm_num)
  have hsq0 : 0 ≤ weightedRigidityBase s D ^ ((1 : ℝ) / 2) := Real.rpow_nonneg ht0.le _
  have hDn : ((D + s : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
    have : ((D + s + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hD
    push_cast at this ⊢
    linarith
  have hexp : ((D + s : ℕ) : ℝ) ^ 2 / 4 ≤ ((n : ℝ) - 1) ^ 2 / 4 := by
    have h0 : (0 : ℝ) ≤ ((D + s : ℕ) : ℝ) := Nat.cast_nonneg _
    have := pow_le_pow_left₀ h0 hDn 2
    linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  have hBn := rigidityBase_mono (show D + s ≤ n by omega)
  have hE0 : (0 : ℝ) ≤ (2 : ℝ) ^ (((D + s : ℕ) : ℝ) ^ 2 / 4) := Real.rpow_nonneg (by norm_num) _
  have hc0 : (0 : ℝ) ≤ 2 * eulerProduct⁻¹ := mul_nonneg (by norm_num) hφ
  unfold weightedTailRigidityConstant tailRigidityBound
  calc
    2 * eulerProduct⁻¹ * rigidityBase (D + s) * weightedRigidityBase s D ^ ((1 : ℝ) / 2) *
        (2 : ℝ) ^ (((D + s : ℕ) : ℝ) ^ 2 / 4) ≤
        2 * eulerProduct⁻¹ * rigidityBase n * 1 * (2 : ℝ) ^ (((n : ℝ) - 1) ^ 2 / 4) := by
      apply mul_le_mul _ hpow hE0 (mul_nonneg (mul_nonneg hc0 hBn0) zero_le_one)
      apply mul_le_mul _ hsqrt hsq0 (mul_nonneg hc0 hBn0)
      exact mul_le_mul_of_nonneg_left hBn hc0
    _ = _ := by ring

/-- The weighted sums over the invariant subspaces of the transported map and of the profile
map agree. -/
theorem tailSymmetryLinear_sum_two_pow (p : CriticalProfile)
    (c : OrbitProfileCoordinates criticalActionPoints p.multiplicity criticalActionSubgroup)
    (A : Type*) [AddCommGroup A] [Module (ZMod 2) A] [Finite A] (s : ℕ) :
    ∑ X : InvariantSubspaces
        ((tailSymmetryLinear p c).prodMap (LinearMap.id : A →ₗ[ZMod 2] A)),
        (2 : ℝ) ^ (s * finrank (ZMod 2) X.1) =
      ∑ X : InvariantSubspaces
        ((profileLinear criticalBinaryQuotients c).prodMap (LinearMap.id : A →ₗ[ZMod 2] A)),
        (2 : ℝ) ^ (s * finrank (ZMod 2) X.1) := by
  have h : (tailSymmetryLinear p c).prodMap (LinearMap.id : A →ₗ[ZMod 2] A) =
      ((criticalImageEquiv p).prodCongr (LinearEquiv.refl (ZMod 2) A)).toLinearMap ∘ₗ
        ((profileLinear criticalBinaryQuotients c).prodMap (LinearMap.id : A →ₗ[ZMod 2] A)) ∘ₗ
          ((criticalImageEquiv p).prodCongr (LinearEquiv.refl (ZMod 2) A)).symm.toLinearMap := by
    apply LinearMap.ext
    rintro ⟨v, x⟩
    simp [tailSymmetryLinear, LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply]
  rw [h, sum_invariantSubspaces_conj_two_pow]

/-- For a symmetry with nonidentity linear map and support `q`, the large relations times the
weighted invariant subspaces are at most `C' y^q`, with the weighted constant `C'` and base
`y`. -/
theorem tailInvariant_pow_large_le (p : CriticalProfile) (T : Type) [Group T] [Finite T]
    (s : ℕ) (hR : 2 ≤ p.rank)
    (ht : weightedRigidityBase s (p.rank + binaryCharacterRank T) ≤ 1)
    (c : OrbitProfileCoordinates criticalActionPoints p.multiplicity criticalActionSubgroup)
    (hc : profileLinear criticalBinaryQuotients c ≠ LinearMap.id) :
    tailLargeRelations (CriticalProfileNonabelianIndex p)
        (criticalProductRank p.abelianRank (criticalProfileNonabelianChoice p) +
          binaryCharacterRank T) (profileSupport criticalBinaryQuotients c).card *
      ∑ Y : InvariantSubspaces ((tailSymmetryLinear p c).prodMap
        (LinearMap.id : BinaryAbelianization T →ₗ[ZMod 2] BinaryAbelianization T)),
          (2 : ℝ) ^ (s * finrank (ZMod 2) Y.1) ≤
      weightedTailRigidityConstant s (p.rank + binaryCharacterRank T) *
        weightedLargeRelationBase s (p.rank + binaryCharacterRank T) ^
          (profileSupport criticalBinaryQuotients c).card := by
  have hφ := euler_positive
  have hrank : criticalProductRank p.abelianRank (criticalProfileNonabelianChoice p) +
      binaryCharacterRank T = p.rank + binaryCharacterRank T := by
    rw [criticalProfile_product_rank]
  have hD : Fintype.card (CriticalProfileNonabelianIndex p) + 1 ≤
      p.rank + binaryCharacterRank T := by
    have h := terminalCritical_two_card_le_rank p.abelianRank (criticalProfileNonabelianChoice p)
    rw [criticalProfile_product_rank] at h
    omega
  have hL := tailLargeRelations_le (CriticalProfileNonabelianIndex p)
    (p.rank + binaryCharacterRank T) (profileSupport criticalBinaryQuotients c).card hD
  have hI := weightedTailInvariantSubspaces_le_support (m := p.multiplicity)
    criticalBinaryQuotients criticalBinaryQuotients_rank_pos (BinaryAbelianization T) s
    (by rw [criticalProfileSpace_finrank, binaryAbelianization_finrank]; exact ht) c hc
  rw [criticalProfileSpace_finrank, binaryAbelianization_finrank] at hI
  rw [hrank, tailSymmetryLinear_sum_two_pow]
  set q := (profileSupport criticalBinaryQuotients c).card
  set D := p.rank + binaryCharacterRank T
  set t := weightedRigidityBase s D
  have ht0 : 0 < t := weightedRigidityBase_pos s D
  have hB : 1 ≤ rigidityBase (D + s) := one_le_rigidityBase _
  have hR0 : 0 ≤ 2 * eulerProduct⁻¹ * ((2 : ℝ) ^ ((D : ℝ) / 128)) ^ q := by
    have : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr hφ.le
    positivity
  have hS0 : 0 ≤ ∑ Y : InvariantSubspaces ((profileLinear criticalBinaryQuotients c).prodMap
      (LinearMap.id : BinaryAbelianization T →ₗ[ZMod 2] BinaryAbelianization T)),
      (2 : ℝ) ^ (s * finrank (ZMod 2) Y.1) := Finset.sum_nonneg fun _ _ ↦ by positivity
  calc
    _ ≤ (2 * eulerProduct⁻¹ * ((2 : ℝ) ^ ((D : ℝ) / 128)) ^ q) *
        (rigidityBase (D + s) * t ^ ((1 : ℝ) / 2) * (t ^ ((1 : ℝ) / 4)) ^ q *
          (2 : ℝ) ^ (((D + s : ℕ) : ℝ) ^ 2 / 4)) :=
      mul_le_mul hL hI hS0 hR0
    _ = (2 * eulerProduct⁻¹ * rigidityBase (D + s) * t ^ ((1 : ℝ) / 2) *
          (2 : ℝ) ^ (((D + s : ℕ) : ℝ) ^ 2 / 4)) *
        (t ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((D : ℝ) / 128)) ^ q := by
      rw [mul_pow]
      ring
    _ = _ := rfl

/-! ### One tail subgroup, weighted -/

section Fibre

variable (p : CriticalProfile) (T : Type) [Group T] [Finite T]

/-- The invariant actual subgroups of the symmetries with nonidentity linear map, weighted by
`|J|^s`, are at most `(|Z| |T|)^s 2 ∏ |K_x| (C' + Σ)`, where `Σ` is the terminal double sum at
rank `R + s` with `τ + k`. -/
theorem sum_tailInvariant_pow_le (s k : ℕ) (hR : 2 ≤ p.rank)
    (ht : weightedRigidityBase s (p.rank + binaryCharacterRank T) ≤ 1)
    (hsmall : (p.rank : ℝ) * 12 * weightedLargeRelationBase s (p.rank + binaryCharacterRank T) ≤
      1 / 2)
    (hk : ((24 : ℝ) * p.rank) ^ 256 ≤ (2 : ℝ) ^ k) :
    ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity criticalActionSubgroup //
        profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
      ∑ J : {J : TerminalActualSubgroups p.abelianRank (criticalProfileNonabelianChoice p) T //
        TailInvariant p.abelianRank (criticalProfileNonabelianChoice p) T
          (tailSymmetryMap p c.1) J.1}, (Nat.card J.1.1 : ℝ) ^ s ≤
      ((Nat.card (criticalProductQuotient p.abelianRank (criticalProfileNonabelianChoice p)).ker :
          ℝ) * Nat.card T) ^ s *
        (2 * (∏ x : ProfileOccurrence p.multiplicity,
            (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)) *
          (weightedTailRigidityConstant s (p.rank + binaryCharacterRank T) +
            terminalGaussianDoubleSum (p.rank + s)
              (Fintype.card (CriticalProfileNonabelianIndex p)) (binaryCharacterRank T)
              (finrank (ZMod 2) (terminalRestrictedInflationKernel T) + k))) := by
  set Zt := ((Nat.card (criticalProductQuotient p.abelianRank
    (criticalProfileNonabelianChoice p)).ker : ℝ) * Nat.card T) ^ s
  have hZt : 0 ≤ Zt := by positivity
  set P := ∏ x : ProfileOccurrence p.multiplicity,
    (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)
  have hP : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  set C := weightedTailRigidityConstant s (p.rank + binaryCharacterRank T)
  have hC : 0 ≤ C := weightedTailRigidityConstant_nonneg _ _
  set y := weightedLargeRelationBase s (p.rank + binaryCharacterRank T)
  have hy : 0 ≤ y := weightedLargeRelationBase_nonneg _ _
  let q : OrbitProfileCoordinates criticalActionPoints p.multiplicity criticalActionSubgroup → ℕ :=
    fun c ↦ (profileSupport criticalBinaryQuotients c).card
  let S : OrbitProfileCoordinates criticalActionPoints p.multiplicity criticalActionSubgroup → ℝ :=
    fun c ↦ tailSmallPowSum p.abelianRank (criticalProfileNonabelianChoice p) T s (q c)
  have hsplit : ∀ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
      criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
      ∑ J : {J : TerminalActualSubgroups p.abelianRank (criticalProfileNonabelianChoice p) T //
        TailInvariant p.abelianRank (criticalProfileNonabelianChoice p) T
          (tailSymmetryMap p c.1) J.1}, (Nat.card J.1.1 : ℝ) ^ s ≤
        Zt * (C * y ^ q c.1 + S c.1) := by
    intro c
    refine (sum_invariant_pow_le_split p.abelianRank (criticalProfileNonabelianChoice p) T
      (tailSymmetryMap p c.1) (tailSymmetryLinear p c.1) (tailSymmetryMap_quotient p c.1) s
      (q c.1)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hZt
    apply add_le_add _ le_rfl
    have hL0 := tailLargeRelations_nonneg (CriticalProfileNonabelianIndex p)
      (criticalProductRank p.abelianRank (criticalProfileNonabelianChoice p) +
        binaryCharacterRank T) (q c.1)
    exact (mul_le_mul_of_nonneg_left (sum_invariantGraphs_pow_le T (tailSymmetryLinear p c.1) s)
      hL0).trans (tailInvariant_pow_large_le p T s hR ht c.1 c.2)
  have hpow : ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
      criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
      y ^ q c.1 ≤ 2 * P :=
    (sum_subtype_le_univ _ (fun c ↦ y ^ q c) fun c ↦ pow_nonneg hy _).trans
      (sum_pow_support_le_two p hy hsmall)
  have hR1 : 1 ≤ p.rank := by omega
  have hX : (0 : ℝ) ≤ 24 * p.rank := by positivity
  have hsmallsum : ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
      criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
      S c.1 ≤ 2 * P * terminalGaussianDoubleSum (p.rank + s)
        (Fintype.card (CriticalProfileNonabelianIndex p)) (binaryCharacterRank T)
        (finrank (ZMod 2) (terminalRestrictedInflationKernel T) + k) := by
    have hds : terminalGaussianDoubleSum
        (criticalProductRank p.abelianRank (criticalProfileNonabelianChoice p) + s)
        (Fintype.card (CriticalProfileNonabelianIndex p)) (binaryCharacterRank T)
        (finrank (ZMod 2) (terminalRestrictedInflationKernel T) + k) =
        terminalGaussianDoubleSum (p.rank + s) (Fintype.card (CriticalProfileNonabelianIndex p))
          (binaryCharacterRank T) (finrank (ZMod 2) (terminalRestrictedInflationKernel T) + k) := by
      rw [criticalProfile_product_rank]
    rw [← hds]
    refine (sum_subtype_le_univ _ S fun c ↦ tailSmallPowSum_nonneg _ _ T _ _).trans ?_
    exact sum_tailSmallPowSum_le p.abelianRank (criticalProfileNonabelianChoice p) T s k q hX hk
      (sum_support_lt_le p hR1)
  calc
    _ ≤ ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
          criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
        Zt * (C * y ^ q c.1 + S c.1) := Finset.sum_le_sum fun c _ ↦ hsplit c
    _ = Zt * (C * ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
          criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
          y ^ q c.1 +
        ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
          criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
          S c.1) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ Zt * (C * (2 * P) + 2 * P * terminalGaussianDoubleSum (p.rank + s)
          (Fintype.card (CriticalProfileNonabelianIndex p)) (binaryCharacterRank T)
          (finrank (ZMod 2) (terminalRestrictedInflationKernel T) + k)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hpow hC) hsmallsum) hZt
    _ = _ := by ring

/-- The actual subgroups over a marked tail, invariant under the critical symmetries and weighted
by `|J|^s`, are at most `(|Z| |T|)^s` times the symmetries with identity linear map times
`tailProfileBound (R + s) c C k`. -/
theorem weightedTailFibre_le (s k C : ℕ) (hR : 2 ≤ p.rank)
    (ht : ∀ D : ℕ, p.rank ≤ D → weightedRigidityBase s D ≤ 1)
    (hsmall : ∀ D : ℕ, p.rank ≤ D →
      (p.rank : ℝ) * 12 * weightedLargeRelationBase s D ≤ 1 / 2)
    (hk : ((24 : ℝ) * p.rank) ^ 256 ≤ (2 : ℝ) ^ k)
    (hd : binaryCharacterRank T + 1 ≤ C)
    (hτ : finrank (ZMod 2) (terminalRestrictedInflationKernel T) ≤ C) :
    ∑ c : CriticalCoordinates p,
      ∑ J : {J : TerminalActualSubgroups p.abelianRank (criticalProfileNonabelianChoice p) T //
        TailInvariant p.abelianRank (criticalProfileNonabelianChoice p) T
          (tailSymmetryMap p c) J.1}, (Nat.card J.1.1 : ℝ) ^ s ≤
      ((Nat.card (criticalProductQuotient p.abelianRank (criticalProfileNonabelianChoice p)).ker :
          ℝ) * Nat.card T) ^ s *
        ((Nat.card {c : CriticalCoordinates p //
            profileLinear criticalBinaryQuotients c = LinearMap.id} : ℝ) *
          tailProfileBound (p.rank + s) (Fintype.card (CriticalProfileNonabelianIndex p)) C k) := by
  set R := p.rank
  set c := Fintype.card (CriticalProfileNonabelianIndex p)
  set d := binaryCharacterRank T
  set τ := finrank (ZMod 2) (terminalRestrictedInflationKernel T)
  set A := BinaryTerminalFullTailCount.prefactor (R + s) c (C + k)
  set W := terminalGaussianWeight (R + s) (C - 1)
  set I := (Nat.card {c : CriticalCoordinates p //
    profileLinear criticalBinaryQuotients c = LinearMap.id} : ℝ)
  set Zt := ((Nat.card (criticalProductQuotient p.abelianRank
    (criticalProfileNonabelianChoice p)).ker : ℝ) * Nat.card T) ^ s
  have hZt : 0 ≤ Zt := by positivity
  have hA : 0 ≤ A := BinaryTerminalFullTailCount.prefactor_nonneg (R + s) c (C + k)
  have hI : 0 ≤ I := Nat.cast_nonneg _
  have hc : 2 * c ≤ R := by
    have h := terminalCritical_two_card_le_rank p.abelianRank (criticalProfileNonabelianChoice p)
    rwa [criticalProfile_product_rank] at h
  have hdC : d ≤ C - 1 := by omega
  have hW : terminalGaussianWeight (R + s) d ≤ W := terminalGaussianWeight_mono_right (R + s) hdC
  have hKL : (∏ x : ProfileOccurrence p.multiplicity,
      (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)) = I := by
    show _ = ((Nat.card {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
      criticalActionSubgroup // profileLinear criticalBinaryQuotients c = LinearMap.id} : ℕ) : ℝ)
    rw [card_identityCoordinates]
    push_cast
    exact Finset.prod_congr rfl fun x _ ↦ by rw [criticalLocalKernel_card]
  -- all actual subgroups over `T`, weighted
  have hact : ∑ J : TerminalActualSubgroups p.abelianRank (criticalProfileNonabelianChoice p) T,
      (Nat.card J.1 : ℝ) ^ s ≤ Zt * (A * W) := by
    have h1 := sum_actual_pow_le p.abelianRank (criticalProfileNonabelianChoice p) T s
    have hds0 : terminalGaussianDoubleSum
        (criticalProductRank p.abelianRank (criticalProfileNonabelianChoice p) + s) c d τ =
        terminalGaussianDoubleSum (R + s) c d τ := by
      rw [criticalProfile_product_rank]
    rw [hds0] at h1
    have h2 := terminalGaussianDoubleSum_hall_le (R + s) c d τ C (by omega) hτ
    have h3 := prefactor_mono_support (R + s) c C k
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hZt)
    calc
      _ ≤ _ := h2
      _ = BinaryTerminalFullTailCount.prefactor (R + s) c C * terminalGaussianWeight (R + s) d := by
        unfold BinaryTerminalFullTailCount.prefactor
        ring
      _ ≤ A * W := mul_le_mul h3 hW (terminalGaussianWeight_pos (R + s) d).le hA
  -- the double sum with `τ + k`
  have hds : terminalGaussianDoubleSum (R + s) c d (τ + k) ≤ A * W := by
    have h2 := terminalGaussianDoubleSum_hall_le (R + s) c d (τ + k) (C + k) (by omega) (by omega)
    calc
      _ ≤ _ := h2
      _ = A * terminalGaussianWeight (R + s) d := by
        unfold A BinaryTerminalFullTailCount.prefactor
        ring
      _ ≤ A * W := mul_le_mul_of_nonneg_left hW hA
  have hrig : weightedTailRigidityConstant s (R + d) ≤ tailRigidityBound (R + s + C) :=
    weightedTailRigidityConstant_le (by omega) (ht (R + d) (Nat.le_add_right R d))
  -- the symmetries with nonidentity linear map
  have hne := sum_tailInvariant_pow_le p T s k hR (ht (R + d) (Nat.le_add_right R d))
    (hsmall (R + d) (Nat.le_add_right R d)) hk
  rw [hKL] at hne
  -- split the symmetries
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun c : CriticalCoordinates p ↦ profileLinear criticalBinaryQuotients c = LinearMap.id)]
  have hid : ∑ c : {c : CriticalCoordinates p //
        profileLinear criticalBinaryQuotients c = LinearMap.id},
      ∑ J : {J : TerminalActualSubgroups p.abelianRank (criticalProfileNonabelianChoice p) T //
        TailInvariant p.abelianRank (criticalProfileNonabelianChoice p) T
          (tailSymmetryMap p c.1) J.1}, (Nat.card J.1.1 : ℝ) ^ s ≤ I * (Zt * (A * W)) := by
    calc
      _ ≤ ∑ _c : {c : CriticalCoordinates p //
            profileLinear criticalBinaryQuotients c = LinearMap.id},
          ∑ J : TerminalActualSubgroups p.abelianRank (criticalProfileNonabelianChoice p) T,
            (Nat.card J.1 : ℝ) ^ s := by
        apply Finset.sum_le_sum
        intro c _
        exact sum_subtype_le_univ _
          (fun J : TerminalActualSubgroups p.abelianRank (criticalProfileNonabelianChoice p) T ↦
            (Nat.card J.1 : ℝ) ^ s) fun J ↦ by positivity
      _ = I * ∑ J : TerminalActualSubgroups p.abelianRank (criticalProfileNonabelianChoice p) T,
            (Nat.card J.1 : ℝ) ^ s := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
      _ ≤ I * (Zt * (A * W)) := mul_le_mul_of_nonneg_left hact hI
  have hne' : ∑ c : {c : CriticalCoordinates p //
        ¬ profileLinear criticalBinaryQuotients c = LinearMap.id},
      ∑ J : {J : TerminalActualSubgroups p.abelianRank (criticalProfileNonabelianChoice p) T //
        TailInvariant p.abelianRank (criticalProfileNonabelianChoice p) T
          (tailSymmetryMap p c.1) J.1}, (Nat.card J.1.1 : ℝ) ^ s ≤
      Zt * (2 * I * (tailRigidityBound (R + s + C) + A * W)) :=
    hne.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add hrig hds) (by positivity)) hZt)
  calc
    _ ≤ I * (Zt * (A * W)) + Zt * (2 * I * (tailRigidityBound (R + s + C) + A * W)) :=
      add_le_add hid hne'
    _ = Zt * (I * tailProfileBound (R + s) c C k) := by
      unfold tailProfileBound
      ring

end Fibre

/-! ### Orbits of a mixed profile, weighted -/

section Burnside

variable {ι : Type} [Fintype ι] (Ω : ι → Type) [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
  (U : ∀ i, Subgroup (Equiv.Perm (Ω i))) (p : CriticalProfile) (m : ι → ℕ)
  (hU : ∀ i, IsPGroup 2 (U i)) {L : ℕ} (occurrences : Fin L ≃ (Σ i, Fin (m i)))
  {P : Subgroup (Equiv.Perm (ModelPoints Ω p m)) → Prop}

/-- Decoding a terminal subgroup keeps its order. -/
theorem card_decodeTerminal (J : Subgroup (TerminalGroup Ω U hU p m occurrences)) :
    Nat.card (decodeTerminal Ω U hU p m occurrences J) = Nat.card J := by
  unfold decodeTerminal decodeSplit BinaryCarrierCriticalOccurrence.decode
  rw [Subgroup.card_map_of_injective (orbitProfileProductAction_injective _ _),
    Subgroup.comap_equiv_eq_map_symm', Subgroup.card_map_of_injective (MulEquiv.injective _),
    Subgroup.comap_equiv_eq_map_symm', Subgroup.card_map_of_injective (MulEquiv.injective _)]

/-- The model subgroups fixed by an extended critical symmetry `c`, weighted by `|K|^s`, are at
most the actual subgroups over the tail subgroups invariant under `c`, weighted by `|J|^s`. -/
theorem sum_fixed_pow_le (c : CriticalCoordinates p) (s : ℕ) :
    ∑ K : {K : ModelFamily Ω U p m P //
      relabelSubgroup (orbitProfileCoordinatePerm (criticalExtension Ω U p m c)) K.1 = K.1},
      (Nat.card K.1.1 : ℝ) ^ s ≤
      ∑ H : Family (occurrenceWord (localFactor Ω U hU) m occurrences),
        ∑ J : {J : TerminalActualSubgroups p.abelianRank (criticalProfileNonabelianChoice p)
            H.1 //
          TailInvariant p.abelianRank (criticalProfileNonabelianChoice p) H.1
            (tailSymmetryMap p c) J.1}, (Nat.card J.1.1 : ℝ) ^ s := by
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
  let v : Fam → ℝ := fun z ↦ (Nat.card z.2.1.1 : ℝ) ^ s
  have hcard : ∀ K, (Nat.card K.1.1 : ℝ) ^ s = v (F K) := by
    intro K
    have h1 : Nat.card (g (F K)) = Nat.card (F K).2.1.1 := by
      show Nat.card (decodeTerminal Ω U hU p m occurrences
        ((F K).2.1.1.map (SubdirectTailImage.inclusion (F K).1.1))) = _
      rw [card_decodeTerminal, Subgroup.card_map_of_injective
        (SubdirectTailImage.inclusion_injective _)]
    rw [← hg K, h1]
  calc
    _ = ∑ K : {K : ModelFamily Ω U p m P //
        relabelSubgroup (orbitProfileCoordinatePerm (criticalExtension Ω U p m c)) K.1 = K.1},
        v (F K) := Finset.sum_congr rfl fun K _ ↦ hcard K
    _ ≤ ∑ z : Fam, v z := sum_comp_le_of_injective F hF v fun z ↦ by positivity
    _ = _ := (Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
        fun _ _ ↦ rfl).trans (Fintype.sum_sigma v)

/-- Weighted Burnside over the symmetries fixing the tail. -/
theorem weightedMixedOrbits_mul_le
    (hnatural : OrbitProfileFamilyNatural (points Ω) (multiplicity p m) (action Ω U)
      (fun K ↦ OrbitProfileFull (action Ω U) 1 K ∧ P K)) (s : ℕ) :
    (∑ᶠ q : @orbitRel.Quotient (MixedSymmetries Ω U p m) (ModelFamily Ω U p m P) _
        (orbitProfileSymmetriesAction hnatural), (Nat.card q.out.1 : ℝ) ^ s) *
        Nat.card (CriticalCoordinates p) ≤
      ∑ c : CriticalCoordinates p,
        ∑ H : Family (occurrenceWord (localFactor Ω U hU) m occurrences),
          ∑ J : {J : TerminalActualSubgroups p.abelianRank (criticalProfileNonabelianChoice p)
              H.1 //
            TailInvariant p.abelianRank (criticalProfileNonabelianChoice p) H.1
              (tailSymmetryMap p c) J.1}, (Nat.card J.1.1 : ℝ) ^ s := by
  have hW := sum_orbits_le_subgroup_orbits (tailFixing Ω U p m) hnatural s
  letI := subgroupRelabelAction (tailFixing Ω U p m) hnatural
  have hφB : ∀ (a : tailFixing Ω U p m) (K : ModelFamily Ω U p m P),
      (Nat.card (a • K).1 : ℝ) ^ s = (Nat.card K.1 : ℝ) ^ s := by
    intro a K
    show (Nat.card (relabelSubgroup ((a : MixedSymmetries Ω U p m) :
      Equiv.Perm (ModelPoints Ω p m)) K.1) : ℝ) ^ s = _
    rw [card_relabelSubgroup_eq]
  have hB := sum_orbits_mul_le_sum (A := tailFixing Ω U p m) (X := ModelFamily Ω U p m P)
    (fun K ↦ (Nat.card K.1 : ℝ) ^ s) (fun K ↦ by positivity) hφB
    (fun a K ↦ relabelSubgroup (((a : MixedSymmetries Ω U p m) :
      Equiv.Perm (ModelPoints Ω p m))) K.1 = K.1)
    (fun K a ha ↦ congrArg Subtype.val (mem_stabilizer_iff.mp ha))
  have hA : Nat.card (tailFixing Ω U p m) = Nat.card (CriticalCoordinates p) :=
    Nat.card_congr (tailFixingEquiv Ω U p m)
  calc
    _ ≤ (∑ᶠ q : orbitRel.Quotient (tailFixing Ω U p m) (ModelFamily Ω U p m P),
          (Nat.card q.out.1 : ℝ) ^ s) * Nat.card (tailFixing Ω U p m) := by
      rw [hA]
      exact mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg _)
    _ ≤ ∑ a : tailFixing Ω U p m,
        ∑ K : {K : ModelFamily Ω U p m P // relabelSubgroup (((a : MixedSymmetries Ω U p m) :
          Equiv.Perm (ModelPoints Ω p m))) K.1 = K.1}, (Nat.card K.1.1 : ℝ) ^ s :=
      hB.trans (le_of_eq (Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
        fun _ _ ↦ rfl))
    _ = ∑ c : CriticalCoordinates p,
        ∑ K : {K : ModelFamily Ω U p m P //
          relabelSubgroup ((((tailFixingEquiv Ω U p m).symm c : tailFixing Ω U p m) :
            MixedSymmetries Ω U p m) : Equiv.Perm (ModelPoints Ω p m)) K.1 = K.1},
          (Nat.card K.1.1 : ℝ) ^ s :=
      Fintype.sum_equiv (tailFixingEquiv Ω U p m) _ _ fun a ↦ by
        rw [Equiv.symm_apply_apply]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro c _
      exact sum_fixed_pow_le Ω U p m hU occurrences c s

/-- The orbits of a mixed profile whose tail subgroups carry the two marks and have order at
most `M`, weighted by `|K|^s`, are at most `w(p) (2^{k(p)} M)^s F tailProfileBound (R + s) c C k`,
where `F` is the number of tail subgroups. -/
theorem weightedTailProfileOrbits_le
    (hnatural : OrbitProfileFamilyNatural (points Ω) (multiplicity p m) (action Ω U)
      (fun K ↦ OrbitProfileFull (action Ω U) 1 K ∧ P K))
    (s k C M : ℕ) (hR : 2 ≤ p.rank)
    (ht : ∀ D : ℕ, p.rank ≤ D → weightedRigidityBase s D ≤ 1)
    (hsmall : ∀ D : ℕ, p.rank ≤ D →
      (p.rank : ℝ) * 12 * weightedLargeRelationBase s D ≤ 1 / 2)
    (hk : ((24 : ℝ) * p.rank) ^ 256 ≤ (2 : ℝ) ^ k)
    (hmarks : ∀ H : Family (occurrenceWord (localFactor Ω U hU) m occurrences),
      binaryCharacterRank H.1 + 1 ≤ C ∧
        finrank (ZMod 2) (terminalRestrictedInflationKernel H.1) ≤ C)
    (hM : ∀ H : Family (occurrenceWord (localFactor Ω U hU) m occurrences), Nat.card H.1 ≤ M) :
    ∑ᶠ q : @orbitRel.Quotient (MixedSymmetries Ω U p m) (ModelFamily Ω U p m P) _
        (orbitProfileSymmetriesAction hnatural), (Nat.card q.out.1 : ℝ) ^ s ≤
      (p.classWeight : ℝ) * ((2 : ℝ) ^ p.kernelRank * M) ^ s *
        Nat.card (Family (occurrenceWord (localFactor Ω U hU) m occurrences)) *
          tailProfileBound (p.rank + s) (Fintype.card (CriticalProfileNonabelianIndex p)) C k := by
  set X := tailProfileBound (p.rank + s) (Fintype.card (CriticalProfileNonabelianIndex p)) C k
  set I := (Nat.card {c : CriticalCoordinates p //
    profileLinear criticalBinaryQuotients c = LinearMap.id} : ℝ)
  set F := (Nat.card (Family (occurrenceWord (localFactor Ω U hU) m occurrences)) : ℝ)
  set Zt := ((2 : ℝ) ^ p.kernelRank * M) ^ s
  have hX : 0 ≤ X := tailProfileBound_nonneg _ _ _ _
  have hI : 0 ≤ I := Nat.cast_nonneg _
  have hB := weightedMixedOrbits_mul_le Ω U p m hU occurrences hnatural s
  rw [Finset.sum_comm] at hB
  have hfib : ∑ H : Family (occurrenceWord (localFactor Ω U hU) m occurrences),
      ∑ c : CriticalCoordinates p,
        ∑ J : {J : TerminalActualSubgroups p.abelianRank (criticalProfileNonabelianChoice p)
            H.1 //
          TailInvariant p.abelianRank (criticalProfileNonabelianChoice p) H.1
            (tailSymmetryMap p c) J.1}, (Nat.card J.1.1 : ℝ) ^ s ≤ F * (Zt * (I * X)) := by
    calc
      _ ≤ ∑ _H : Family (occurrenceWord (localFactor Ω U hU) m occurrences), Zt * (I * X) := by
        apply Finset.sum_le_sum
        intro H _
        refine (weightedTailFibre_le p H.1 s k C hR ht hsmall hk (hmarks H).1
          (hmarks H).2).trans ?_
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hI hX)
        apply pow_le_pow_left₀ (by positivity)
        rw [OrderMoments.criticalProductQuotient_ker_card]
        push_cast
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hM H) (by positivity)
      _ = F * (Zt * (I * X)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
  have hN : (0 : ℝ) < Nat.card (orbitProfileSymmetries criticalActionPoints p.multiplicity
      criticalActionSubgroup) := by
    exact_mod_cast Nat.card_pos
  have hcard : (Nat.card (CriticalCoordinates p) : ℝ) =
      Nat.card (orbitProfileSymmetries criticalActionPoints p.multiplicity
        criticalActionSubgroup) := by
    exact_mod_cast Nat.card_congr (orbitProfileSymmetriesEquiv criticalActionPoints
      p.multiplicity criticalActionSubgroup)
  have hw : (p.classWeight : ℝ) = I / Nat.card (orbitProfileSymmetries criticalActionPoints
      p.multiplicity criticalActionSubgroup) := by
    rw [← identityCoordinates_div_card p, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  rw [hcard] at hB
  rw [hw, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hN]
  refine (hB.trans hfib).trans (le_of_eq ?_)
  ring

end Burnside

end SymmetricSubgroupAsymptotics
