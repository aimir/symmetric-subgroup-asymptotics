module

public import SymmetricSubgroupAsymptotics.GroupTheory.OrbitProfileProduct
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ProfileClasses
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

/-!
# Profile symmetries acting on the product group and its binary quotient

A profile symmetry with coordinates `c = (s, n)` (a permutation `s i` of the occurrences of each
action and a normalizer element `n i j` on each occurrence) conjugates the product of the local
actions into itself: the occurrence `j` is carried to `s i j` by conjugation with `n i j`
(`profileProductConj`, `orbitProfileProductAction_conj`). So relabelling a full model subgroup
by the symmetry corresponds to mapping its product subgroup by this automorphism
(`comap_relabel_eq_map`).

Given surjective binary quotients `q i` of the local groups whose kernels the normalizers
preserve, each normalizer element induces a linear map of the local quotient
(`localConjLinear`), and the symmetry induces the block-monomial linear map `profileLinear c` of
the product quotient, compatible with the automorphism (`profileQuotient_conj`). The image of a
subgroup in the quotient is carried along (`profileImage_map_conj`).
-/

set_option autoImplicit false
noncomputable section

namespace SymmetricSubgroupAsymptotics

local instance profileSymmetryActionPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section Induced

variable {G A : Type*} [Group G] [AddCommGroup A] [Module (ZMod 2) A]

/-- An endomorphism preserving the kernel of `q` respects equality in the quotient. -/
theorem quotient_map_congr (q : G →* Multiplicative A) (α : G →* G)
    (hα : ∀ g, q g = 1 → q (α g) = 1) {g h : G} (hgh : q g = q h) : q (α g) = q (α h) := by
  have h1 : q (g * h⁻¹) = 1 := by simp [hgh]
  simpa [mul_inv_eq_one] using hα _ h1

/-- The linear map of a binary quotient induced by an endomorphism preserving the kernel. -/
def inducedLinear (q : G →* Multiplicative A) (hq : Function.Surjective q) (α : G →* G)
    (hα : ∀ g, q g = 1 → q (α g) = 1) : A →ₗ[ZMod 2] A :=
  AddMonoidHom.toZModLinearMap 2
    { toFun := fun a ↦ Multiplicative.toAdd (q (α (Function.surjInv hq (Multiplicative.ofAdd a))))
      map_zero' := by
        have h : q (α (Function.surjInv hq (Multiplicative.ofAdd (0 : A)))) = 1 :=
          hα _ ((Function.surjInv_eq hq _).trans ofAdd_zero)
        show Multiplicative.toAdd (q (α (Function.surjInv hq (Multiplicative.ofAdd (0 : A))))) = 0
        rw [h, toAdd_one]
      map_add' := fun a b ↦ by
        show Multiplicative.toAdd (q (α (Function.surjInv hq (Multiplicative.ofAdd (a + b))))) =
          Multiplicative.toAdd (q (α (Function.surjInv hq (Multiplicative.ofAdd a)))) +
            Multiplicative.toAdd (q (α (Function.surjInv hq (Multiplicative.ofAdd b))))
        rw [← toAdd_mul, ← map_mul q, ← map_mul α]
        refine congrArg Multiplicative.toAdd (quotient_map_congr q α hα ?_)
        rw [map_mul, Function.surjInv_eq hq, Function.surjInv_eq hq, Function.surjInv_eq hq,
          ofAdd_add] }

theorem inducedLinear_apply (q : G →* Multiplicative A) (hq : Function.Surjective q)
    (α : G →* G) (hα : ∀ g, q g = 1 → q (α g) = 1) (g : G) :
    inducedLinear q hq α hα (Multiplicative.toAdd (q g)) = Multiplicative.toAdd (q (α g)) := by
  show Multiplicative.toAdd
      (q (α (Function.surjInv hq (Multiplicative.ofAdd (Multiplicative.toAdd (q g)))))) = _
  exact congrArg Multiplicative.toAdd
    (quotient_map_congr q α hα ((Function.surjInv_eq hq _).trans (ofAdd_toAdd _)))

end Induced

variable {ι : Type*} {Ω : ι → Type*} {m : ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}

/-- Conjugation by a normalizer element, as an endomorphism of the local group. -/
def normalizerConj (i : ι) (n : Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i)))) :
    U i →* U i where
  toFun u := ⟨n * u * n⁻¹, (Subgroup.mem_normalizer_iff.mp n.2 u).mp u.2⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' u v := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group

@[simp] theorem normalizerConj_apply_coe (i : ι)
    (n : Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i)))) (u : U i) :
    ((normalizerConj i n u : U i) : Equiv.Perm (Ω i)) = n * u * n⁻¹ := rfl

/-- The automorphism of the product group induced by a profile symmetry. -/
def profileProductConj (c : OrbitProfileCoordinates Ω m U) :
    OrbitProfileProductGroup m U →* OrbitProfileProductGroup m U where
  toFun y i j := normalizerConj i (c.2 i ((c.1 i).symm j)) (y i ((c.1 i).symm j))
  map_one' := by
    funext i j
    exact map_one _
  map_mul' y z := by
    funext i j
    exact map_mul _ _ _

theorem profileProductConj_injective (c : OrbitProfileCoordinates Ω m U) :
    Function.Injective (profileProductConj c) := by
  intro y z h
  funext i j
  have h' := congrFun (congrFun h i) (c.1 i j)
  simp only [profileProductConj, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.symm_apply_apply] at h'
  apply Subtype.ext
  have h'' := congrArg Subtype.val h'
  simp only [normalizerConj_apply_coe] at h''
  simpa using h''

/-- Conjugating the product action by the symmetry permutation applies the automorphism. -/
theorem orbitProfileProductAction_conj (c : OrbitProfileCoordinates Ω m U)
    (y : OrbitProfileProductGroup m U) :
    orbitProfileProductAction m U (profileProductConj c y) =
      orbitProfileCoordinatePerm c * orbitProfileProductAction m U y *
        (orbitProfileCoordinatePerm c)⁻¹ := by
  apply Equiv.ext
  rintro ⟨i, j, x⟩
  simp [orbitProfileProductAction, orbitProfileProductPermutation, orbitProfileCoordinatePerm,
    profileProductConj, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

/-- Relabelling a subgroup of the product range by a profile symmetry corresponds to mapping its
product subgroup by the induced automorphism. -/
theorem comap_relabel_eq_map (c : OrbitProfileCoordinates Ω m U)
    {K : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m))}
    (hK : K ≤ (orbitProfileProductAction m U).range) :
    (relabelSubgroup (orbitProfileCoordinatePerm c) K).comap (orbitProfileProductAction m U) =
      (K.comap (orbitProfileProductAction m U)).map (profileProductConj c) := by
  ext y
  rw [Subgroup.mem_comap, relabelSubgroup_eq_toConjAct_smul,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, ConjAct.toConjAct_smul]
  constructor
  · intro hy
    obtain ⟨y', hy'⟩ := hK hy
    refine ⟨y', ?_, ?_⟩
    · show y' ∈ K.comap (orbitProfileProductAction m U)
      rw [Subgroup.mem_comap, hy']
      exact hy
    · apply orbitProfileProductAction_injective m U
      rw [orbitProfileProductAction_conj, hy']
      group
  · rintro ⟨y', hy', rfl⟩
    rw [orbitProfileProductAction_conj]
    have he : (orbitProfileCoordinatePerm c)⁻¹ * (orbitProfileCoordinatePerm c *
        orbitProfileProductAction m U y' * (orbitProfileCoordinatePerm c)⁻¹) *
        (orbitProfileCoordinatePerm c)⁻¹⁻¹ = orbitProfileProductAction m U y' := by group
    rw [he]
    exact hy'

/-- Surjective binary quotients of the local groups whose kernels the normalizers preserve. -/
structure LocalBinaryQuotients (U : ∀ i, Subgroup (Equiv.Perm (Ω i))) where
  rank : ι → ℕ
  quotient : ∀ i, U i →* Multiplicative (Fin (rank i) → ZMod 2)
  surjective : ∀ i, Function.Surjective (quotient i)
  ker_invariant : ∀ i (n : Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i)))) (u : U i),
    quotient i u = 1 → quotient i (normalizerConj i n u) = 1

variable (Q : LocalBinaryQuotients U)

/-- The linear map of a local quotient induced by a normalizer element. -/
def localConjLinear (i : ι) (n : Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i)))) :
    (Fin (Q.rank i) → ZMod 2) →ₗ[ZMod 2] (Fin (Q.rank i) → ZMod 2) :=
  inducedLinear (Q.quotient i) (Q.surjective i) (normalizerConj i n) (Q.ker_invariant i n)

theorem localConjLinear_apply (i : ι) (n : Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i))))
    (u : U i) :
    localConjLinear Q i n (Multiplicative.toAdd (Q.quotient i u)) =
      Multiplicative.toAdd (Q.quotient i (normalizerConj i n u)) :=
  inducedLinear_apply _ _ _ _ u

/-- The binary quotient space of the product: one local quotient for each occurrence. -/
abbrev ProfileSpace (m : ι → ℕ) (Q : LocalBinaryQuotients U) :=
  ∀ i, Fin (m i) → Fin (Q.rank i) → ZMod 2

/-- The product binary quotient. -/
def profileQuotient : OrbitProfileProductGroup m U →* Multiplicative (ProfileSpace m Q) where
  toFun y := Multiplicative.ofAdd fun i j ↦ Multiplicative.toAdd (Q.quotient i (y i j))
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i j
    simp
  map_mul' y z := by
    apply Multiplicative.toAdd.injective
    funext i j
    simp [toAdd_mul]

theorem profileQuotient_apply (y : OrbitProfileProductGroup m U) (i : ι) (j : Fin (m i)) :
    Multiplicative.toAdd (profileQuotient Q y) i j = Multiplicative.toAdd (Q.quotient i (y i j)) :=
  rfl

theorem profileQuotient_surjective : Function.Surjective (profileQuotient (m := m) Q) := by
  intro v
  refine ⟨fun i j ↦ Function.surjInv (Q.surjective i)
    (Multiplicative.ofAdd (Multiplicative.toAdd v i j)), ?_⟩
  apply Multiplicative.toAdd.injective
  funext i j
  rw [profileQuotient_apply, Function.surjInv_eq (Q.surjective i), toAdd_ofAdd]

/-- The block-monomial linear map induced by a profile symmetry. -/
def profileLinear (c : OrbitProfileCoordinates Ω m U) :
    ProfileSpace m Q →ₗ[ZMod 2] ProfileSpace m Q where
  toFun v i j := localConjLinear Q i (c.2 i ((c.1 i).symm j)) (v i ((c.1 i).symm j))
  map_add' v w := by
    funext i j
    simp [map_add]
  map_smul' a v := by
    funext i j
    simp [map_smul]

theorem profileLinear_apply (c : OrbitProfileCoordinates Ω m U) (v : ProfileSpace m Q)
    (i : ι) (j : Fin (m i)) :
    profileLinear Q c v i (c.1 i j) = localConjLinear Q i (c.2 i j) (v i j) := by
  simp [profileLinear]

/-- The automorphism and the linear map are compatible with the quotient. -/
theorem profileQuotient_conj (c : OrbitProfileCoordinates Ω m U)
    (y : OrbitProfileProductGroup m U) :
    Multiplicative.toAdd (profileQuotient Q (profileProductConj c y)) =
      profileLinear Q c (Multiplicative.toAdd (profileQuotient Q y)) := by
  funext i j
  rw [profileQuotient_apply]
  simp only [profileLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [profileQuotient_apply, localConjLinear_apply]
  rfl

/-- The image of a subgroup of the product in the binary quotient, as a subspace. -/
def profileImage (H : Subgroup (OrbitProfileProductGroup m U)) :
    Submodule (ZMod 2) (ProfileSpace m Q) :=
  AddSubgroup.toZModSubmodule 2 (Subgroup.toAddSubgroup' (H.map (profileQuotient Q)))

theorem mem_profileImage (H : Subgroup (OrbitProfileProductGroup m U)) (v : ProfileSpace m Q) :
    v ∈ profileImage Q H ↔ ∃ y ∈ H, Multiplicative.toAdd (profileQuotient Q y) = v := by
  simp only [profileImage, AddSubgroup.mem_toZModSubmodule, Subgroup.mem_toAddSubgroup',
    Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, he⟩
    exact ⟨y, hy, by rw [he]; rfl⟩
  · rintro ⟨y, hy, he⟩
    exact ⟨y, hy, by rw [← he]; rfl⟩

/-- Mapping a subgroup by the automorphism maps its image by the linear map. -/
theorem profileImage_map_conj (c : OrbitProfileCoordinates Ω m U)
    (H : Subgroup (OrbitProfileProductGroup m U)) :
    profileImage Q (H.map (profileProductConj c)) = (profileImage Q H).map (profileLinear Q c) := by
  ext v
  rw [mem_profileImage, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, (mem_profileImage Q H _).mpr ⟨y, hy, rfl⟩, (profileQuotient_conj Q c y).symm⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (mem_profileImage Q H u).mp hu
    exact ⟨profileProductConj c y, ⟨y, hy, rfl⟩, profileQuotient_conj Q c y⟩

end SymmetricSubgroupAsymptotics
