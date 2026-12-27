module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.RigiditySum
public import SymmetricSubgroupAsymptotics.Binary.TerminalGraphClassification

@[expose] public section

/-!
# Invariant graphs over a fixed tail

Let `V` and `A` be binary spaces. A subspace `U` of `V` and a linear map `f : A → V/U` have the
graph `{(v, x) | v + U = f x}`, a subspace of `V × A` (`tailGraphSubspace`), and the graph
determines the pair (`tailGraphSubspace_injective`). For a finite group `T` with binary
abelianization `A`, if the subgroup `terminalLinearQuotientGraph U f` of `V × T` is invariant
under `ρ × 1` for a linear map `ρ` of `V`, then the graph is invariant under `ρ × 1`
(`tailGraphSubspace_le_comap`). So these subgroups number at most the invariant subspaces of
`ρ × 1` (`sum_invariantTailGraphs_le`).

The fixed space of `ρ × 1` is the fixed space of `ρ` times `A`
(`finrank_ker_prodMap_id_sub`), so `ρ × 1 - 1` has the rank of `ρ - 1`. Hence, for a profile
symmetry, the rigidity bound holds in dimension `R + d` with the same exponent in the support,
where `R` is the dimension of the profile space and `d` that of `A`
(`tailInvariantSubspaces_card_le_support`). Conjugate linear maps have equally many invariant
subspaces (`card_invariantSubspaces_conj`).
-/

set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics

open Module

section Graphs

variable {V A : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup A] [Module (ZMod 2) A]

/-- The graph `{(v, x) | v + U = f x}` of a linear map `f : A → V/U`. -/
def tailGraphSubspace (U : Submodule (ZMod 2) V) (f : A →ₗ[ZMod 2] V ⧸ U) :
    Submodule (ZMod 2) (V × A) :=
  LinearMap.ker (U.mkQ.comp (LinearMap.fst (ZMod 2) V A) - f.comp (LinearMap.snd (ZMod 2) V A))

theorem mem_tailGraphSubspace {U : Submodule (ZMod 2) V} {f : A →ₗ[ZMod 2] V ⧸ U}
    {x : V × A} : x ∈ tailGraphSubspace U f ↔ U.mkQ x.1 = f x.2 := by
  rw [tailGraphSubspace, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

/-- The graph determines the subspace and the map. -/
theorem tailGraphSubspace_injective :
    Function.Injective (fun x : Σ U : Submodule (ZMod 2) V, A →ₗ[ZMod 2] V ⧸ U ↦
      tailGraphSubspace x.1 x.2) := by
  rintro ⟨U₁, f₁⟩ ⟨U₂, f₂⟩ h
  simp only at h
  have hU : U₁ = U₂ := by
    ext v
    have h1 : (v, (0 : A)) ∈ tailGraphSubspace U₁ f₁ ↔ (v, (0 : A)) ∈ tailGraphSubspace U₂ f₂ := by
      rw [h]
    simp only [mem_tailGraphSubspace, map_zero, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at h1
    exact h1
  subst hU
  have hf : f₁ = f₂ := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, hv⟩ := U₁.mkQ_surjective (f₁ x)
    have h1 : (v, x) ∈ tailGraphSubspace U₁ f₁ := mem_tailGraphSubspace.mpr hv
    rw [h] at h1
    exact hv.symm.trans (mem_tailGraphSubspace.mp h1)
  rw [hf]

variable {T : Type*} [Group T] [Finite T]

/-- If the subgroup graph is invariant under `ρ × 1`, so is the subspace graph. -/
theorem tailGraphSubspace_le_comap (ρ : V →ₗ[ZMod 2] V) (U : Submodule (ZMod 2) V)
    (f : BinaryAbelianization T →ₗ[ZMod 2] V ⧸ U)
    (hinv : ∀ y ∈ terminalLinearQuotientGraph U f,
      ((Multiplicative.ofAdd (ρ y.1.toAdd), y.2) : Multiplicative V × T) ∈
        terminalLinearQuotientGraph U f) :
    tailGraphSubspace U f ≤
      (tailGraphSubspace U f).comap (ρ.prodMap (LinearMap.id : BinaryAbelianization T →ₗ[ZMod 2]
        BinaryAbelianization T)) := by
  intro x hx
  rw [Submodule.mem_comap, mem_tailGraphSubspace]
  obtain ⟨t, ht⟩ := binaryAbelianizationMap_surjective T x.2
  have hy : ((Multiplicative.ofAdd x.1, t.toMul) : Multiplicative V × T) ∈
      terminalLinearQuotientGraph U f := by
    rw [mem_terminalLinearQuotientGraph]
    change f (binaryAbelianizationMap T t) = U.mkQ x.1
    rw [ht]
    exact (mem_tailGraphSubspace.mp hx).symm
  have h := hinv _ hy
  rw [mem_terminalLinearQuotientGraph] at h
  change f (binaryAbelianizationMap T t) = U.mkQ (ρ x.1) at h
  rw [ht] at h
  exact h.symm

attribute [local instance] Fintype.ofFinite

local instance finiteLinearMaps {D F : Type*} [AddCommGroup D] [Module (ZMod 2) D]
    [AddCommGroup F] [Module (ZMod 2) F] [Finite D] [Finite F] :
    Finite (D →ₗ[ZMod 2] F) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

local instance finiteQuotient [Finite V] (U : Submodule (ZMod 2) V) : Finite (V ⧸ U) :=
  Finite.of_surjective U.mkQ U.mkQ_surjective

open Classical in
/-- The subspaces and maps whose subgroup graph is invariant under `ρ × 1` number at most the
invariant subspaces of `ρ × 1`. -/
theorem sum_invariantTailGraphs_le [Finite V] (ρ : V →ₗ[ZMod 2] V) :
    (∑ U : Submodule (ZMod 2) V, ∑ f : BinaryAbelianization T →ₗ[ZMod 2] V ⧸ U,
      if ∀ y ∈ terminalLinearQuotientGraph U f,
          ((Multiplicative.ofAdd (ρ y.1.toAdd), y.2) : Multiplicative V × T) ∈
            terminalLinearQuotientGraph U f then (1 : ℝ) else 0) ≤
      Nat.card (InvariantSubspaces (ρ.prodMap (LinearMap.id :
        BinaryAbelianization T →ₗ[ZMod 2] BinaryAbelianization T))) := by
  let P : (Σ U : Submodule (ZMod 2) V, BinaryAbelianization T →ₗ[ZMod 2] V ⧸ U) → Prop :=
    fun x ↦ ∀ y ∈ terminalLinearQuotientGraph x.1 x.2,
      ((Multiplicative.ofAdd (ρ y.1.toAdd), y.2) : Multiplicative V × T) ∈
        terminalLinearQuotientGraph x.1 x.2
  have hinj := Nat.card_le_card_of_injective
    (fun x : {x // P x} ↦ (⟨tailGraphSubspace x.1.1 x.1.2,
      tailGraphSubspace_le_comap ρ x.1.1 x.1.2 x.2⟩ :
        InvariantSubspaces (ρ.prodMap (LinearMap.id :
          BinaryAbelianization T →ₗ[ZMod 2] BinaryAbelianization T))))
    (fun x x' h ↦ Subtype.ext (tailGraphSubspace_injective (congrArg Subtype.val h)))
  calc
    _ = ∑ x : (Σ U : Submodule (ZMod 2) V, BinaryAbelianization T →ₗ[ZMod 2] V ⧸ U),
        if P x then (1 : ℝ) else 0 := by
      rw [Fintype.sum_sigma]
    _ = (Nat.card {x // P x} : ℝ) := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    _ ≤ _ := by exact_mod_cast hinj

end Graphs

section Rank

variable {V A : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup A] [Module (ZMod 2) A]
  [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) A]

/-- The fixed space of `ρ × 1` is the fixed space of `ρ` times `A`. -/
theorem finrank_ker_prodMap_id_sub (ρ : V →ₗ[ZMod 2] V) :
    finrank (ZMod 2) (LinearMap.ker (ρ.prodMap (LinearMap.id : A →ₗ[ZMod 2] A) - LinearMap.id)) =
      finrank (ZMod 2) (LinearMap.ker (ρ - LinearMap.id)) + finrank (ZMod 2) A := by
  have h : ρ.prodMap (LinearMap.id : A →ₗ[ZMod 2] A) - LinearMap.id =
      (ρ - LinearMap.id).prodMap 0 := by
    apply LinearMap.ext
    intro x
    apply Prod.ext <;> simp
  rw [h, LinearMap.ker_prodMap, LinearMap.ker_zero,
    ((LinearMap.ker (ρ - LinearMap.id)).prodEquiv (⊤ : Submodule (ZMod 2) A)).finrank_eq,
    Module.finrank_prod, finrank_top]

omit [FiniteDimensional (ZMod 2) V] in
/-- Conjugate linear maps have equally many invariant subspaces. -/
theorem card_invariantSubspaces_conj {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (e : V ≃ₗ[ZMod 2] W) (g : V →ₗ[ZMod 2] V) :
    Nat.card (InvariantSubspaces (e.toLinearMap ∘ₗ g ∘ₗ e.symm.toLinearMap)) =
      Nat.card (InvariantSubspaces g) := by
  apply Nat.card_congr
  refine
    { toFun := fun S ↦ ⟨S.1.comap e.toLinearMap, ?_⟩
      invFun := fun S ↦ ⟨S.1.map e.toLinearMap, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro v hv
    rw [Submodule.mem_comap] at hv ⊢
    rw [Submodule.mem_comap]
    have h := S.2 hv
    rw [Submodule.mem_comap] at h
    simpa using h
  · intro w hw
    rw [Submodule.mem_comap]
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
    refine Submodule.mem_map.mpr ⟨g v, S.2 hv, ?_⟩
    simp
  · intro S
    apply Subtype.ext
    exact Submodule.map_comap_eq_of_surjective e.surjective S.1
  · intro S
    apply Subtype.ext
    exact Submodule.comap_map_eq_of_injective e.injective S.1

end Rank

section Rigidity

variable {ι : Type*} {Ω : ι → Type*} {m : ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}
  (Q : LocalBinaryQuotients U)
variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]

/-- For a symmetry with nonidentity linear map `ρ`, the invariant subspaces of `ρ × 1` on the
profile space times `A` number at most `B t^{1/2} (t^{1/4})^q 2^{D^2/4}`, where `D = R + dim A`,
`B` is the rigidity base of `D`, `t = B 2^{-D/16}` and `q` the support of the symmetry. -/
theorem tailInvariantSubspaces_card_le_support (hrank : ∀ i, 1 ≤ Q.rank i)
    (A : Type*) [AddCommGroup A] [Module (ZMod 2) A] [Finite A]
    (ht : rigidityBase (finrank (ZMod 2) (ProfileSpace m Q) + finrank (ZMod 2) A) *
      (2 : ℝ) ^ (-((finrank (ZMod 2) (ProfileSpace m Q) + finrank (ZMod 2) A : ℕ) : ℝ) / 16) ≤ 1)
    (c : OrbitProfileCoordinates Ω m U) (hc : profileLinear Q c ≠ LinearMap.id) :
    (Nat.card (InvariantSubspaces
        ((profileLinear Q c).prodMap (LinearMap.id : A →ₗ[ZMod 2] A))) : ℝ) ≤
      rigidityBase (finrank (ZMod 2) (ProfileSpace m Q) + finrank (ZMod 2) A) *
        (rigidityBase (finrank (ZMod 2) (ProfileSpace m Q) + finrank (ZMod 2) A) *
          (2 : ℝ) ^ (-((finrank (ZMod 2) (ProfileSpace m Q) + finrank (ZMod 2) A : ℕ) : ℝ) / 16)) ^
            ((1 : ℝ) / 2) *
        ((rigidityBase (finrank (ZMod 2) (ProfileSpace m Q) + finrank (ZMod 2) A) *
          (2 : ℝ) ^ (-((finrank (ZMod 2) (ProfileSpace m Q) + finrank (ZMod 2) A : ℕ) : ℝ) / 16)) ^
            ((1 : ℝ) / 4)) ^ (profileSupport Q c).card *
        (2 : ℝ) ^ (((finrank (ZMod 2) (ProfileSpace m Q) + finrank (ZMod 2) A : ℕ) : ℝ) ^ 2 / 4) := by
  classical
  haveI : FiniteDimensional (ZMod 2) A := Module.Finite.of_finite
  set R := finrank (ZMod 2) (ProfileSpace m Q)
  set d := finrank (ZMod 2) A
  set D := R + d with hD
  set B := rigidityBase D
  set t : ℝ := B * (2 : ℝ) ^ (-(D : ℝ) / 16)
  have hB : 1 ≤ B := one_le_rigidityBase D
  have ht0 : 0 < t := mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)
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
  have hrig := invariantSubspaces_card_le_rank D (V := ProfileSpace m Q × A)
    (by rw [Module.finrank_prod]) _ hinj
  have hrf : D - finrank (ZMod 2) (LinearMap.ker
      ((profileLinear Q c).prodMap (LinearMap.id : A →ₗ[ZMod 2] A) - LinearMap.id)) = R - f := by
    rw [hker]
    change R + d - (f + d) = R - f
    omega
  rw [hrf] at hrig
  refine hrig.trans ?_
  -- `B^{r+1} 2^{D^2/4 - rD/16} = B t^r 2^{D^2/4}`.
  have hsplit : B ^ (R - f + 1) * (2 : ℝ) ^ ((D : ℝ) ^ 2 / 4 - ((R - f : ℕ) : ℝ) * D / 16) =
      B * t ^ ((R - f : ℕ) : ℝ) * (2 : ℝ) ^ ((D : ℝ) ^ 2 / 4) := by
    rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg (by norm_num) _), ← Real.rpow_mul
      (by norm_num), Real.rpow_natCast, pow_succ]
    rw [show (D : ℝ) ^ 2 / 4 - ((R - f : ℕ) : ℝ) * D / 16 =
      (D : ℝ) ^ 2 / 4 + (-(D : ℝ) / 16 * ((R - f : ℕ) : ℝ)) by ring, Real.rpow_add (by norm_num)]
    ring
  rw [hsplit]
  have htr : t ^ ((R - f : ℕ) : ℝ) ≤
      t ^ ((1 : ℝ) / 2) * (t ^ ((1 : ℝ) / 4)) ^ (profileSupport Q c).card := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
    apply Real.rpow_le_rpow_of_exponent_ge ht0 ht
    have h1 : (1 : ℝ) ≤ ((R - f : ℕ) : ℝ) := by exact_mod_cast hr1
    have h2 : ((profileSupport Q c).card : ℝ) ≤ 2 * ((R - f : ℕ) : ℝ) := by exact_mod_cast hsupp
    linarith
  calc
    B * t ^ ((R - f : ℕ) : ℝ) * (2 : ℝ) ^ ((D : ℝ) ^ 2 / 4) ≤
        B * (t ^ ((1 : ℝ) / 2) * (t ^ ((1 : ℝ) / 4)) ^ (profileSupport Q c).card) *
          (2 : ℝ) ^ ((D : ℝ) ^ 2 / 4) := by gcongr
    _ = _ := by ring

end Rigidity

end SymmetricSubgroupAsymptotics
