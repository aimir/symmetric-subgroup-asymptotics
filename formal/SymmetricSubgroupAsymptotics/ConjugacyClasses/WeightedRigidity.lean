module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.TailGraphRigidity
public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedBenchmark

@[expose] public section

/-!
# Invariant subspaces weighted by a power of two

Let `g` be a linear map of a binary space `V`, let `r` be the rank of `g - 1`, and let `A` be a
binary space of dimension `d`. A `g`-invariant subspace `X` and a linear map `φ : X → A` with
`φ ∘ g = φ` on `X` have a graph in `V × A`. The graph is invariant under `g × 1`
(`subspaceGraph_le_comap`), and it determines the pair (`subspaceGraph_injective`). Such maps
vanish on `(g - 1) X`, a space of dimension at most `r`, so there are at least `2^{d (dim X - r)}`
of them (`card_invariantMaps_ge`). Hence `∑_X 2^{d dim X}` is at most `2^{d r}` times the number
of invariant subspaces of `g × 1` (`sum_invariantSubspaces_two_pow_le`).

The map `g × 1` has the rank of `g - 1`, so the rigidity bound in dimension `D = R + d` bounds this
sum by `B t^r 2^{D^2/4}`, where `B` is the rigidity base of `D` and `t = 2^d B 2^{-D/16}`
(`sum_invariantSubspaces_two_pow_le_rank`). For the profile symmetries this gives the bounds of
`RigiditySum` with this `t` (`weightedInvariantSubspaces_le_support`,
`sum_weightedInvariantSubspaces_le`). Finally `2^{D^2/4} ≤ 2^{1/4 + d^2/4} G_R(d)/φ`
(`two_pow_shifted_quadratic_le`).
-/

set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics

open Module

attribute [local instance] Fintype.ofFinite

local instance weightedRigidityFiniteLinearMaps {D F : Type*} [AddCommGroup D] [Module (ZMod 2) D]
    [AddCommGroup F] [Module (ZMod 2) F] [Finite D] [Finite F] :
    Finite (D →ₗ[ZMod 2] F) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

section Graph

variable {V A : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup A] [Module (ZMod 2) A]

/-- The graph `{(x, φ x)}` of a linear map on a subspace. -/
def subspaceGraph (X : Submodule (ZMod 2) V) (φ : X →ₗ[ZMod 2] A) :
    Submodule (ZMod 2) (V × A) :=
  LinearMap.range (X.subtype.prod φ)

theorem mem_subspaceGraph {X : Submodule (ZMod 2) V} {φ : X →ₗ[ZMod 2] A} {y : V × A} :
    y ∈ subspaceGraph X φ ↔ ∃ x : X, (x : V) = y.1 ∧ φ x = y.2 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl, rfl⟩
  · rintro ⟨x, h1, h2⟩
    exact ⟨x, Prod.ext h1 h2⟩

/-- The linear maps on an invariant subspace that are constant along `g`. -/
abbrev InvariantMaps (A : Type*) [AddCommGroup A] [Module (ZMod 2) A] (g : V →ₗ[ZMod 2] V)
    (X : InvariantSubspaces g) :=
  {φ : X.1 →ₗ[ZMod 2] A // ∀ x : X.1, φ ⟨g x, Submodule.mem_comap.mp (X.2 x.2)⟩ = φ x}

/-- The graph of a map constant along `g` is invariant under `g × 1`. -/
theorem subspaceGraph_le_comap (g : V →ₗ[ZMod 2] V) (X : InvariantSubspaces g)
    (φ : InvariantMaps A g X) :
    subspaceGraph X.1 φ.1 ≤
      (subspaceGraph X.1 φ.1).comap (g.prodMap (LinearMap.id : A →ₗ[ZMod 2] A)) := by
  intro y hy
  obtain ⟨x, h1, h2⟩ := mem_subspaceGraph.mp hy
  rw [Submodule.mem_comap, mem_subspaceGraph]
  refine ⟨⟨g x, Submodule.mem_comap.mp (X.2 x.2)⟩, ?_, ?_⟩
  · show g (x : V) = g y.1
    rw [h1]
  · show φ.1 ⟨g x, Submodule.mem_comap.mp (X.2 x.2)⟩ = y.2
    rw [φ.2 x, h2]

/-- The graph determines the subspace and the map. -/
theorem subspaceGraph_injective (g : V →ₗ[ZMod 2] V) :
    Function.Injective (fun x : (Σ X : InvariantSubspaces g, InvariantMaps A g X) ↦
      subspaceGraph x.1.1 x.2.1) := by
  rintro ⟨X₁, φ₁⟩ ⟨X₂, φ₂⟩ h
  simp only at h
  have hX : X₁ = X₂ := by
    apply Subtype.ext
    ext v
    constructor
    · intro hv
      have h1 : (v, φ₁.1 ⟨v, hv⟩) ∈ subspaceGraph X₂.1 φ₂.1 := by
        rw [← h]
        exact mem_subspaceGraph.mpr ⟨⟨v, hv⟩, rfl, rfl⟩
      obtain ⟨x, hx, -⟩ := mem_subspaceGraph.mp h1
      have hx' : (x : V) = v := hx
      rw [← hx']
      exact x.2
    · intro hv
      have h1 : (v, φ₂.1 ⟨v, hv⟩) ∈ subspaceGraph X₁.1 φ₁.1 := by
        rw [h]
        exact mem_subspaceGraph.mpr ⟨⟨v, hv⟩, rfl, rfl⟩
      obtain ⟨x, hx, -⟩ := mem_subspaceGraph.mp h1
      have hx' : (x : V) = v := hx
      rw [← hx']
      exact x.2
  subst hX
  have hφ : φ₁ = φ₂ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have h1 : ((x : V), φ₁.1 x) ∈ subspaceGraph X₁.1 φ₂.1 := by
      rw [← h]
      exact mem_subspaceGraph.mpr ⟨x, rfl, rfl⟩
    obtain ⟨x', hx', hφ'⟩ := mem_subspaceGraph.mp h1
    obtain rfl : x' = x := Subtype.ext hx'
    exact hφ'.symm
  subst hφ
  rfl

/-- The maps constant along `g` vanish on `(g - 1) X`, so they number at least
`2^{d (dim X - r)}`. -/
theorem card_invariantMaps_ge [Finite V] [Finite A] (g : V →ₗ[ZMod 2] V)
    (X : InvariantSubspaces g) :
    2 ^ (finrank (ZMod 2) A *
        (finrank (ZMod 2) X.1 - finrank (ZMod 2) (LinearMap.range (g - LinearMap.id)))) ≤
      Nat.card (InvariantMaps A g X) := by
  classical
  haveI : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  haveI : FiniteDimensional (ZMod 2) A := Module.Finite.of_finite
  set gX : X.1 →ₗ[ZMod 2] X.1 := g.restrict (fun x hx ↦ Submodule.mem_comap.mp (X.2 hx))
  set W : Submodule (ZMod 2) X.1 := LinearMap.range (gX - LinearMap.id)
  have hmem : ∀ x : X.1,
      (⟨g x, Submodule.mem_comap.mp (X.2 x.2)⟩ : X.1) - x ∈ W :=
    fun x ↦ LinearMap.mem_range.mpr ⟨x, rfl⟩
  let F : (X.1 ⧸ W →ₗ[ZMod 2] A) → InvariantMaps A g X := fun ψ ↦
    ⟨ψ.comp W.mkQ, fun x ↦ by
      have h := (Submodule.Quotient.eq W).mpr (hmem x)
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
      rw [h]⟩
  have hF : Function.Injective F := fun ψ₁ ψ₂ h ↦
    Submodule.linearMap_qext W (congrArg Subtype.val h)
  have hcard := Nat.card_le_card_of_injective F hF
  have hQ : Nat.card (X.1 ⧸ W →ₗ[ZMod 2] A) =
      2 ^ (finrank (ZMod 2) (X.1 ⧸ W) * finrank (ZMod 2) A) := by
    letI : Fintype (X.1 ⧸ W →ₗ[ZMod 2] A) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
      Module.finrank_linearMap]
  have hW : finrank (ZMod 2) W ≤ finrank (ZMod 2) (LinearMap.range (g - LinearMap.id)) := by
    rw [← Submodule.finrank_map_subtype_eq X.1 W]
    apply Submodule.finrank_mono
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hw
    exact LinearMap.mem_range.mpr ⟨x, rfl⟩
  have hq := Submodule.finrank_quotient_add_finrank W
  refine le_trans ?_ hcard
  rw [hQ]
  apply Nat.pow_le_pow_right (by norm_num)
  rw [mul_comm]
  apply Nat.mul_le_mul_right
  omega

/-- `∑_X 2^{d dim X}` over the `g`-invariant subspaces is at most `2^{d r}` times the number of
invariant subspaces of `g × 1`, where `r` is the rank of `g - 1` and `d = dim A`. -/
theorem sum_invariantSubspaces_two_pow_le [Finite V] [Finite A] (g : V →ₗ[ZMod 2] V) :
    ∑ X : InvariantSubspaces g, (2 : ℝ) ^ (finrank (ZMod 2) A * finrank (ZMod 2) X.1) ≤
      (2 : ℝ) ^ (finrank (ZMod 2) A * finrank (ZMod 2) (LinearMap.range (g - LinearMap.id))) *
        Nat.card (InvariantSubspaces (g.prodMap (LinearMap.id : A →ₗ[ZMod 2] A))) := by
  set r := finrank (ZMod 2) (LinearMap.range (g - LinearMap.id))
  set d := finrank (ZMod 2) A
  have hterm : ∀ X : InvariantSubspaces g, (2 : ℝ) ^ (d * finrank (ZMod 2) X.1) ≤
      (2 : ℝ) ^ (d * r) * (Nat.card (InvariantMaps A g X) : ℝ) := by
    intro X
    have h := card_invariantMaps_ge (A := A) g X
    have h' : (2 : ℝ) ^ (d * (finrank (ZMod 2) X.1 - r)) ≤ Nat.card (InvariantMaps A g X) := by
      exact_mod_cast h
    calc
      (2 : ℝ) ^ (d * finrank (ZMod 2) X.1) ≤
          (2 : ℝ) ^ (d * r + d * (finrank (ZMod 2) X.1 - r)) := by
        apply pow_le_pow_right₀ (by norm_num)
        rw [← mul_add]
        exact Nat.mul_le_mul_left _ (by omega)
      _ = (2 : ℝ) ^ (d * r) * (2 : ℝ) ^ (d * (finrank (ZMod 2) X.1 - r)) := pow_add _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h' (by positivity)
  have hinj := Nat.card_le_card_of_injective
    (fun x : (Σ X : InvariantSubspaces g, InvariantMaps A g X) ↦
      (⟨subspaceGraph x.1.1 x.2.1, subspaceGraph_le_comap g x.1 x.2⟩ :
        InvariantSubspaces (g.prodMap (LinearMap.id : A →ₗ[ZMod 2] A))))
    (fun x y h ↦ subspaceGraph_injective g (congrArg Subtype.val h))
  rw [Nat.card_sigma] at hinj
  calc
    _ ≤ ∑ X : InvariantSubspaces g, (2 : ℝ) ^ (d * r) * (Nat.card (InvariantMaps A g X) : ℝ) :=
      Finset.sum_le_sum fun X _ ↦ hterm X
    _ = (2 : ℝ) ^ (d * r) *
        ((∑ X : InvariantSubspaces g, Nat.card (InvariantMaps A g X) : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hinj) (by positivity)

/-- With the rigidity bound in dimension `D = R + d`: the weighted sum is at most
`B (2^d B 2^{-D/16})^r 2^{D^2/4}`, where `r = R - dim ker (g - 1)`. -/
theorem sum_invariantSubspaces_two_pow_le_rank [Finite V] [Finite A] (R : ℕ)
    (hR : finrank (ZMod 2) V = R) (g : V →ₗ[ZMod 2] V) (hg : Function.Injective g) :
    ∑ X : InvariantSubspaces g, (2 : ℝ) ^ (finrank (ZMod 2) A * finrank (ZMod 2) X.1) ≤
      rigidityBase (R + finrank (ZMod 2) A) *
        ((2 : ℝ) ^ finrank (ZMod 2) A * rigidityBase (R + finrank (ZMod 2) A) *
          (2 : ℝ) ^ (-((R + finrank (ZMod 2) A : ℕ) : ℝ) / 16)) ^
            (R - finrank (ZMod 2) (LinearMap.ker (g - LinearMap.id))) *
        (2 : ℝ) ^ (((R + finrank (ZMod 2) A : ℕ) : ℝ) ^ 2 / 4) := by
  haveI : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  haveI : FiniteDimensional (ZMod 2) A := Module.Finite.of_finite
  set d := finrank (ZMod 2) A
  set D := R + d with hD
  set f := finrank (ZMod 2) (LinearMap.ker (g - LinearMap.id))
  set B := rigidityBase D
  have hB : 1 ≤ B := one_le_rigidityBase D
  have hrange : finrank (ZMod 2) (LinearMap.range (g - LinearMap.id)) = R - f := by
    have h := LinearMap.finrank_range_add_finrank_ker (g - LinearMap.id)
    rw [hR] at h
    omega
  have hgraph := sum_invariantSubspaces_two_pow_le (A := A) g
  rw [hrange] at hgraph
  have hker := finrank_ker_prodMap_id_sub (A := A) g
  have hinj : Function.Injective (g.prodMap (LinearMap.id : A →ₗ[ZMod 2] A)) := by
    rw [LinearMap.coe_prodMap]
    exact hg.prodMap Function.injective_id
  have hrig := invariantSubspaces_card_le_rank D (V := V × A)
    (by rw [Module.finrank_prod, hR]) _ hinj
  have hrf : D - finrank (ZMod 2) (LinearMap.ker
      (g.prodMap (LinearMap.id : A →ₗ[ZMod 2] A) - LinearMap.id)) = R - f := by
    rw [hker]
    change R + d - (f + d) = R - f
    omega
  rw [hrf] at hrig
  refine hgraph.trans ?_
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (d * (R - f)) := by positivity
  refine (mul_le_mul_of_nonneg_left hrig h2).trans (le_of_eq ?_)
  -- `2^{d r} B^{r+1} 2^{D^2/4 - r D/16} = B (2^d B 2^{-D/16})^r 2^{D^2/4}`.
  have hsplit : (2 : ℝ) ^ ((D : ℝ) ^ 2 / 4 - ((R - f : ℕ) : ℝ) * D / 16) =
      (2 : ℝ) ^ ((D : ℝ) ^ 2 / 4) * ((2 : ℝ) ^ (-(D : ℝ) / 16)) ^ (R - f) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(D : ℝ) / 16)), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [hsplit, pow_succ, mul_pow, mul_pow, pow_mul]
  ring

end Graph

/-! ### Profile symmetries -/

section Profile

variable {ι : Type*} {Ω : ι → Type*} {m : ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}
  (Q : LocalBinaryQuotients U)
variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]

/-- The base `t = 2^s B 2^{-D/16}` of the weighted rigidity bound, with `D = R + s`. -/
def weightedRigidityBase (s R : ℕ) : ℝ :=
  (2 : ℝ) ^ s * rigidityBase (R + s) * (2 : ℝ) ^ (-((R + s : ℕ) : ℝ) / 16)

theorem weightedRigidityBase_pos (s R : ℕ) : 0 < weightedRigidityBase s R := by
  unfold weightedRigidityBase
  have := one_le_rigidityBase (R + s)
  have : (0 : ℝ) < rigidityBase (R + s) := by linarith
  positivity

/-- For a symmetry with nonidentity linear map `ρ`, `∑ 2^{s dim X}` over the `ρ`-invariant
subspaces is at most `B t^{1/2} (t^{1/4})^q 2^{D^2/4}`, where `D = R + s`, `B` is the rigidity
base of `D`, `t = 2^s B 2^{-D/16}` and `q` is the support of the symmetry. -/
theorem weightedInvariantSubspaces_le_support (hrank : ∀ i, 1 ≤ Q.rank i) (s : ℕ)
    (ht : weightedRigidityBase s (finrank (ZMod 2) (ProfileSpace m Q)) ≤ 1)
    (c : OrbitProfileCoordinates Ω m U) (hc : profileLinear Q c ≠ LinearMap.id) :
    ∑ X : InvariantSubspaces (profileLinear Q c), (2 : ℝ) ^ (s * finrank (ZMod 2) X.1) ≤
      rigidityBase (finrank (ZMod 2) (ProfileSpace m Q) + s) *
        weightedRigidityBase s (finrank (ZMod 2) (ProfileSpace m Q)) ^ ((1 : ℝ) / 2) *
        (weightedRigidityBase s (finrank (ZMod 2) (ProfileSpace m Q)) ^ ((1 : ℝ) / 4)) ^
          (profileSupport Q c).card *
        (2 : ℝ) ^ (((finrank (ZMod 2) (ProfileSpace m Q) + s : ℕ) : ℝ) ^ 2 / 4) := by
  set R := finrank (ZMod 2) (ProfileSpace m Q)
  set B := rigidityBase (R + s)
  set t := weightedRigidityBase s R
  have hB : 1 ≤ B := one_le_rigidityBase _
  have ht0 : 0 < t := weightedRigidityBase_pos s R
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
  have hw := sum_invariantSubspaces_two_pow_le_rank (A := Fin s → ZMod 2) R rfl
    (profileLinear Q c) (profileLinear_injective Q c)
  simp only [Module.finrank_fin_fun] at hw
  refine hw.trans ?_
  have htr : t ^ (R - f) ≤ t ^ ((1 : ℝ) / 2) * (t ^ ((1 : ℝ) / 4)) ^ (profileSupport Q c).card := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le,
      ← Real.rpow_add ht0]
    apply Real.rpow_le_rpow_of_exponent_ge ht0 ht
    have h1 : (1 : ℝ) ≤ ((R - f : ℕ) : ℝ) := by exact_mod_cast hr1
    have h2 : ((profileSupport Q c).card : ℝ) ≤ 2 * ((R - f : ℕ) : ℝ) := by exact_mod_cast hsupp
    linarith
  have hD : (0 : ℝ) ≤ (2 : ℝ) ^ (((R + s : ℕ) : ℝ) ^ 2 / 4) := by positivity
  change B * t ^ (R - f) * (2 : ℝ) ^ (((R + s : ℕ) : ℝ) ^ 2 / 4) ≤ _
  calc
    B * t ^ (R - f) * (2 : ℝ) ^ (((R + s : ℕ) : ℝ) ^ 2 / 4) ≤
        B * (t ^ ((1 : ℝ) / 2) * (t ^ ((1 : ℝ) / 4)) ^ (profileSupport Q c).card) *
          (2 : ℝ) ^ (((R + s : ℕ) : ℝ) ^ 2 / 4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htr (by linarith)) hD
    _ = _ := by ring

open Classical in
/-- The weighted invariant subspaces of all symmetries with nonidentity linear map. -/
theorem sum_weightedInvariantSubspaces_le [Fintype (OrbitProfileCoordinates Ω m U)]
    (hrank : ∀ i, 1 ≤ Q.rank i) (s J : ℕ)
    (hJ : ∀ i, Nat.card (Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i)))) ≤
      J * Nat.card (LocalKernel Q i))
    (ht : weightedRigidityBase s (finrank (ZMod 2) (ProfileSpace m Q)) ≤ 1)
    (hsmall : (Fintype.card (ProfileOccurrence m) : ℝ) * J *
      weightedRigidityBase s (finrank (ZMod 2) (ProfileSpace m Q)) ^ ((1 : ℝ) / 4) ≤ 1 / 2) :
    ∑ c : {c : OrbitProfileCoordinates Ω m U // profileLinear Q c ≠ LinearMap.id},
        ∑ X : InvariantSubspaces (profileLinear Q c.1), (2 : ℝ) ^ (s * finrank (ZMod 2) X.1) ≤
      2 * rigidityBase (finrank (ZMod 2) (ProfileSpace m Q) + s) *
        weightedRigidityBase s (finrank (ZMod 2) (ProfileSpace m Q)) ^ ((1 : ℝ) / 2) *
        (∏ x : ProfileOccurrence m, (Nat.card (LocalKernel Q x.1) : ℝ)) *
        (2 : ℝ) ^ (((finrank (ZMod 2) (ProfileSpace m Q) + s : ℕ) : ℝ) ^ 2 / 4) := by
  classical
  set R := finrank (ZMod 2) (ProfileSpace m Q)
  set B := rigidityBase (R + s)
  set t := weightedRigidityBase s R
  set M := Fintype.card (ProfileOccurrence m)
  set KL : ℝ := ∏ x : ProfileOccurrence m, (Nat.card (LocalKernel Q x.1) : ℝ)
  set E : ℝ := (2 : ℝ) ^ (((R + s : ℕ) : ℝ) ^ 2 / 4)
  have hB : 1 ≤ B := one_le_rigidityBase _
  have ht0 : 0 < t := weightedRigidityBase_pos s R
  have hKL : 0 ≤ KL := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hone : ∀ c : OrbitProfileCoordinates Ω m U, profileLinear Q c ≠ LinearMap.id →
      ∑ X : InvariantSubspaces (profileLinear Q c), (2 : ℝ) ^ (s * finrank (ZMod 2) X.1) ≤
        B * t ^ ((1 : ℝ) / 2) * (t ^ ((1 : ℝ) / 4)) ^ (profileSupport Q c).card * E :=
    fun c hc ↦ by convert weightedInvariantSubspaces_le_support Q hrank s ht c hc
  set y : ℝ := t ^ ((1 : ℝ) / 4)
  have hy : 0 ≤ y := Real.rpow_nonneg ht0.le _
  have hmoment := sum_pow_support_le (m := m) Q J hJ hy
  have hgeom : ∑ k ∈ Finset.range (M + 1), ((M : ℝ) * J * y) ^ k ≤ 2 := by
    calc
      _ ≤ ∑ k ∈ Finset.range (M + 1), (1 / (2 : ℝ)) ^ k := by
        apply Finset.sum_le_sum
        intro k _
        exact pow_le_pow_left₀ (mul_nonneg (by positivity) hy) hsmall k
      _ ≤ 2 := sum_geometric_two_le _
  have hE : 0 ≤ E := Real.rpow_nonneg (by norm_num) _
  have hC : 0 ≤ B * t ^ ((1 : ℝ) / 2) * E :=
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ht0.le _)) hE
  calc
    _ ≤ ∑ c : {c : OrbitProfileCoordinates Ω m U // profileLinear Q c ≠ LinearMap.id},
        B * t ^ ((1 : ℝ) / 2) * y ^ (profileSupport Q c.1).card * E :=
      Finset.sum_le_sum fun c _ ↦ hone c.1 c.2
    _ ≤ ∑ c : OrbitProfileCoordinates Ω m U,
        B * t ^ ((1 : ℝ) / 2) * y ^ (profileSupport Q c).card * E := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun c ↦ profileLinear Q c ≠ LinearMap.id)
        (fun c ↦ by simp) (fun c ↦ B * t ^ ((1 : ℝ) / 2) * y ^ (profileSupport Q c).card * E)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun c _ _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (by linarith)
          (Real.rpow_nonneg ht0.le _)) (pow_nonneg hy _)) hE
    _ = B * t ^ ((1 : ℝ) / 2) * E *
        ∑ c : OrbitProfileCoordinates Ω m U, y ^ (profileSupport Q c).card := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ ≤ B * t ^ ((1 : ℝ) / 2) * E * (KL * 2) :=
      mul_le_mul_of_nonneg_left (hmoment.trans (mul_le_mul_of_nonneg_left hgeom hKL)) hC
    _ = _ := by ring

end Profile

/-- `2^{(R+s)^2/4} ≤ 2^{1/4 + s^2/4} G_R(s)/φ`. -/
theorem two_pow_shifted_quadratic_le (s R : ℕ) :
    (2 : ℝ) ^ (((R + s : ℕ) : ℝ) ^ 2 / 4) ≤
      (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) *
        ((OrderMoments.weightedGaussianSum s R : ℝ) / eulerProduct) := by
  have hφ := euler_positive
  have hlow := OrderMoments.weightedGaussianSum_lower s R
  have hsplit : (2 : ℝ) ^ (((R + s : ℕ) : ℝ) ^ 2 / 4) =
      (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) *
        (2 : ℝ) ^ (((R : ℝ) ^ 2 - 1) / 4 + (s : ℝ) * R / 2) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  rw [hsplit]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [le_div_iff₀ hφ]
  linarith

end SymmetricSubgroupAsymptotics
