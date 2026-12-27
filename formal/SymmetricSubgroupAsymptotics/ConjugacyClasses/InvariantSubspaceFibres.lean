module

public import SymmetricSubgroupAsymptotics.Statements
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Finiteness.Cardinality

@[expose] public section

/-!
# Invariant subspaces above a quotient

Let `N` be an endomorphism of a finite binary space `V`, with kernel `F`. Above each subspace of
`V/F`, the `N`-invariant subspaces number at most the subspaces of `F`
(`invariantFibre_card_le`). The proof: if `π W = B`, then `W` contains `Nbar B`, where `Nbar` is
the injective map `V/F → V` induced by `N`, and `W` is recovered from its intersection with
`F + L₀`, for a lift `L₀` of a complement of `π (Nbar B)` in `B`. These intersections contain
`Nbar (B ∩ ker (π ∘ Nbar))`, of the same dimension as `L₀`, so they range over the subspaces of a
space of the dimension of `F`.

For a linear map `g` and `N = g - 1`, every `g`-invariant subspace is `N`-invariant, and its image
in `V/F` is invariant under the map induced by `g`. So the subspaces invariant under `g` number at
most the subspaces of the fixed space of `g` times the invariant subspaces of the quotient
(`invariantSubspaces_card_le_fixed_mul`).
-/

set_option autoImplicit false
noncomputable section

namespace SymmetricSubgroupAsymptotics

local instance invariantSubspaceFibresPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

open Module Submodule

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- The subspaces invariant under an endomorphism. -/
abbrev InvariantSubspaces (g : V →ₗ[ZMod 2] V) := {W : Submodule (ZMod 2) V // W ≤ W.comap g}

/-- A binary space of dimension `d` has `binarySubspaceCount d` subspaces. -/
theorem card_submodule_eq_binarySubspaceCount [FiniteDimensional (ZMod 2) V] :
    Nat.card (Submodule (ZMod 2) V) = binarySubspaceCount (finrank (ZMod 2) V) := by
  unfold binarySubspaceCount
  exact Nat.card_congr (Submodule.orderIsoMapComap (LinearEquiv.ofFinrankEq V
    (Fin (finrank (ZMod 2) V) → ZMod 2) (by simp))).toEquiv

/-- The subspaces between `Y` and `M` number at most the subspaces of a space of dimension
`dim M - dim Y`. -/
theorem card_submodule_interval_le [FiniteDimensional (ZMod 2) V] {Y M : Submodule (ZMod 2) V}
    (hYM : Y ≤ M) :
    Nat.card {S : Submodule (ZMod 2) V // Y ≤ S ∧ S ≤ M} ≤
      binarySubspaceCount (finrank (ZMod 2) M - finrank (ZMod 2) Y) := by
  classical
  let Q : Submodule (ZMod 2) M := Y.comap M.subtype
  haveI : Finite (M ⧸ Q) := Module.finite_of_finite (ZMod 2)
  let f : {S : Submodule (ZMod 2) V // Y ≤ S ∧ S ≤ M} → Submodule (ZMod 2) (M ⧸ Q) :=
    fun S ↦ (S.val.comap M.subtype).map Q.mkQ
  have hf : Function.Injective f := by
    intro S T h
    have hS : Q ≤ S.val.comap M.subtype := Submodule.comap_mono S.property.1
    have hT : Q ≤ T.val.comap M.subtype := Submodule.comap_mono T.property.1
    have hc : S.val.comap M.subtype = T.val.comap M.subtype := by
      have h' := congrArg (Submodule.comap Q.mkQ) h
      simp only [f, Submodule.comap_map_mkQ] at h'
      rwa [sup_eq_right.mpr hS, sup_eq_right.mpr hT] at h'
    apply Subtype.ext
    have hS' := Submodule.map_comap_subtype M S.val
    have hT' := Submodule.map_comap_subtype M T.val
    rw [inf_eq_right.mpr S.property.2] at hS'
    rw [inf_eq_right.mpr T.property.2] at hT'
    rw [← hS', ← hT', hc]
  have hQ : finrank (ZMod 2) Q = finrank (ZMod 2) Y :=
    (Submodule.comapSubtypeEquivOfLe hYM).finrank_eq
  have hdim : finrank (ZMod 2) (M ⧸ Q) = finrank (ZMod 2) M - finrank (ZMod 2) Y := by
    have h := Submodule.finrank_quotient_add_finrank Q
    omega
  calc
    _ ≤ Nat.card (Submodule (ZMod 2) (M ⧸ Q)) := Nat.card_le_card_of_injective f hf
    _ = _ := by rw [card_submodule_eq_binarySubspaceCount, hdim]

/-- The subspaces invariant under `N` with a prescribed image in `V / ker N`. -/
abbrev InvariantFibre (N : V →ₗ[ZMod 2] V) (B : Submodule (ZMod 2) (V ⧸ LinearMap.ker N)) :=
  {W : Submodule (ZMod 2) V // W ≤ W.comap N ∧ W.map (LinearMap.ker N).mkQ = B}

/-- Above each subspace of `V / ker N`, the `N`-invariant subspaces number at most the
subspaces of `ker N`. -/
theorem invariantFibre_card_le [FiniteDimensional (ZMod 2) V] (N : V →ₗ[ZMod 2] V)
    (B : Submodule (ZMod 2) (V ⧸ LinearMap.ker N)) :
    Nat.card (InvariantFibre N B) ≤ binarySubspaceCount (finrank (ZMod 2) (LinearMap.ker N)) := by
  classical
  haveI : Finite V := Module.finite_of_finite (ZMod 2)
  rcases isEmpty_or_nonempty (InvariantFibre N B) with hE | hne
  · rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  obtain ⟨W₀⟩ := hne
  let F := LinearMap.ker N
  let π := F.mkQ
  let Nb : V ⧸ F →ₗ[ZMod 2] V := F.liftQ N le_rfl
  have hNb (x : V) : Nb (π x) = N x := by simp [Nb, π]
  have hNb_inj : Function.Injective Nb := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot F N le_rfl le_rfl
  -- Every member of the fibre contains `Nbar B`.
  have hcontains (W : InvariantFibre N B) : B.map Nb ≤ W.val := by
    rintro y ⟨b, hb, rfl⟩
    rw [← W.property.2] at hb
    obtain ⟨w, hw, rfl⟩ := hb
    rw [hNb]
    exact W.property.1 hw
  let f : V ⧸ F →ₗ[ZMod 2] V ⧸ F := π ∘ₗ Nb
  let B₁ : Submodule (ZMod 2) (V ⧸ F) := B.map f
  have hB₁ : B₁ ≤ B := by
    rintro x ⟨b, hb, rfl⟩
    rw [← W₀.property.2]
    exact ⟨Nb b, hcontains W₀ ⟨b, hb, rfl⟩, rfl⟩
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl B₁
  let B₂ : Submodule (ZMod 2) (V ⧸ F) := q ⊓ B
  have hsup : B₁ ⊔ B₂ = B := by
    have h := sup_inf_assoc_of_le q hB₁
    rw [hq.sup_eq_top, top_inf_eq] at h
    exact h.symm
  have hinf : B₁ ⊓ B₂ = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_left B₁ inf_le_left).trans hq.inf_eq_bot.le)
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective (Submodule.range_mkQ F)
  have hπs (x : V ⧸ F) : π (s x) = x := LinearMap.congr_fun hs x
  have hs_inj : Function.Injective s := fun x y h ↦ by
    rw [← hπs x, ← hπs y, h]
  let L₀ : Submodule (ZMod 2) V := B₂.map s
  let M : Submodule (ZMod 2) V := F ⊔ L₀
  let Y : Submodule (ZMod 2) V := (B ⊓ LinearMap.ker f).map Nb
  -- Each member of the fibre is recovered from its intersection with `M`.
  have hrecover (W : InvariantFibre N B) : W.val = (W.val ⊓ M) ⊔ B.map Nb := by
    apply le_antisymm
    · intro w hw
      have hπw : π w ∈ B := by
        rw [← W.property.2]
        exact ⟨w, hw, rfl⟩
      rw [← hsup] at hπw
      obtain ⟨b₁, hb₁, b₂, hb₂, hsum⟩ := Submodule.mem_sup.mp hπw
      obtain ⟨b, hb, rfl⟩ := hb₁
      have hy : Nb b ∈ W.val := hcontains W ⟨b, hb, rfl⟩
      have hl : s b₂ ∈ L₀ := ⟨b₂, hb₂, rfl⟩
      have hF : w - Nb b - s b₂ ∈ F := by
        have h0 : π (w - Nb b - s b₂) = 0 := by
          rw [map_sub, map_sub, hπs, ← hsum]
          change f b + b₂ - f b - b₂ = 0
          abel
        exact (Submodule.Quotient.mk_eq_zero F).mp h0
      have hM : w - Nb b ∈ W.val ⊓ M := by
        refine ⟨W.val.sub_mem hw hy, ?_⟩
        have h := Submodule.add_mem_sup hF hl
        simpa using h
      have h := Submodule.add_mem_sup hM (Submodule.mem_map_of_mem (f := Nb) hb)
      simpa using h
    · exact sup_le inf_le_left (hcontains W)
  have hY (W : InvariantFibre N B) : Y ≤ W.val ⊓ M := by
    refine le_inf ((Submodule.map_mono inf_le_left).trans (hcontains W)) ?_
    rintro y ⟨c, hc, rfl⟩
    apply Submodule.mem_sup_left
    exact (Submodule.Quotient.mk_eq_zero F).mp (LinearMap.mem_ker.mp hc.2)
  -- Dimensions.
  have hFL : F ⊓ L₀ = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxF, b₂, hb₂, rfl⟩
    have h0 : π (s b₂) = 0 := by
      change F.mkQ (s b₂) = 0
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact hxF
    rw [hπs] at h0
    rw [h0, map_zero]
    exact Submodule.zero_mem _
  have hL₀ : finrank (ZMod 2) L₀ = finrank (ZMod 2) B₂ :=
    (Submodule.equivMapOfInjective s hs_inj B₂).finrank_eq.symm
  have hM : finrank (ZMod 2) M = finrank (ZMod 2) F + finrank (ZMod 2) B₂ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq F L₀
    rw [hFL, finrank_bot, hL₀] at h
    show finrank (ZMod 2) ↥(F ⊔ L₀) = _
    omega
  have hB : finrank (ZMod 2) B = finrank (ZMod 2) B₁ + finrank (ZMod 2) B₂ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq B₁ B₂
    rw [hsup, hinf, finrank_bot] at h
    omega
  have hrank : finrank (ZMod 2) B₁ + finrank (ZMod 2) ↥(B ⊓ LinearMap.ker f) =
      finrank (ZMod 2) B := by
    have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict B)
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
    have hk : finrank (ZMod 2) ((LinearMap.ker f).comap B.subtype) =
        finrank (ZMod 2) ↥(B ⊓ LinearMap.ker f) := by
      rw [← Submodule.map_comap_subtype B (LinearMap.ker f), Submodule.finrank_map_subtype_eq]
    rw [hk] at h
    exact h
  have hYdim : finrank (ZMod 2) Y = finrank (ZMod 2) ↥(B ⊓ LinearMap.ker f) :=
    (Submodule.equivMapOfInjective Nb hNb_inj (B ⊓ LinearMap.ker f)).finrank_eq.symm
  have hgap : finrank (ZMod 2) M - finrank (ZMod 2) Y = finrank (ZMod 2) F := by
    omega
  -- The injection into an interval.
  have hYM : Y ≤ M := (hY W₀).trans inf_le_right
  let g : InvariantFibre N B → {S : Submodule (ZMod 2) V // Y ≤ S ∧ S ≤ M} :=
    fun W ↦ ⟨W.val ⊓ M, hY W, inf_le_right⟩
  have hg : Function.Injective g := by
    intro W W' h
    apply Subtype.ext
    rw [hrecover W, hrecover W']
    exact congrArg (· ⊔ B.map Nb) (congrArg Subtype.val h)
  calc
    Nat.card (InvariantFibre N B) ≤ Nat.card {S : Submodule (ZMod 2) V // Y ≤ S ∧ S ≤ M} :=
      Nat.card_le_card_of_injective g hg
    _ ≤ binarySubspaceCount (finrank (ZMod 2) M - finrank (ZMod 2) Y) :=
      card_submodule_interval_le hYM
    _ = _ := by rw [hgap]

/-- The kernel of `g - 1` is invariant under `g`. -/
theorem fixedSpace_le_comap (g : V →ₗ[ZMod 2] V) :
    LinearMap.ker (g - LinearMap.id) ≤ (LinearMap.ker (g - LinearMap.id)).comap g := by
  intro x hx
  have hx' : g x = x := by
    have h := LinearMap.mem_ker.mp hx
    simpa [sub_eq_zero] using h
  rw [Submodule.mem_comap, hx']
  exact hx

/-- The map induced by `g` on the quotient by its fixed space. -/
def fixedQuotientMap (g : V →ₗ[ZMod 2] V) :
    V ⧸ LinearMap.ker (g - LinearMap.id) →ₗ[ZMod 2] V ⧸ LinearMap.ker (g - LinearMap.id) :=
  (LinearMap.ker (g - LinearMap.id)).mapQ _ g (fixedSpace_le_comap g)

/-- The subspaces invariant under `g` number at most the subspaces of its fixed space times the
subspaces of the quotient invariant under the induced map. -/
theorem invariantSubspaces_card_le_fixed_mul [Finite V] [FiniteDimensional (ZMod 2) V]
    (g : V →ₗ[ZMod 2] V) :
    Nat.card (InvariantSubspaces g) ≤
      binarySubspaceCount (finrank (ZMod 2) (LinearMap.ker (g - LinearMap.id))) *
        Nat.card (InvariantSubspaces (fixedQuotientMap g)) := by
  classical
  haveI : Finite (V ⧸ LinearMap.ker (g - LinearMap.id)) := Module.finite_of_finite (ZMod 2)
  haveI : Fintype (InvariantSubspaces (fixedQuotientMap g)) := Fintype.ofFinite _
  set N := g - LinearMap.id with hN
  set F := LinearMap.ker N
  have hNinv (W : InvariantSubspaces g) : W.val ≤ W.val.comap N := by
    intro w hw
    rw [Submodule.mem_comap, hN, LinearMap.sub_apply, LinearMap.id_apply]
    exact W.val.sub_mem (W.property hw) hw
  have hquot (W : InvariantSubspaces g) :
      W.val.map F.mkQ ≤ (W.val.map F.mkQ).comap (fixedQuotientMap g) := by
    rintro _ ⟨w, hw, rfl⟩
    rw [Submodule.mem_comap]
    refine ⟨g w, W.property hw, ?_⟩
    simp [fixedQuotientMap, N, F]
  let e : InvariantSubspaces g →
      Σ B : InvariantSubspaces (fixedQuotientMap g), InvariantFibre N B.val :=
    fun W ↦ ⟨⟨W.val.map F.mkQ, hquot W⟩, ⟨W.val, hNinv W, rfl⟩⟩
  have he : Function.Injective e := by
    intro W W' h
    apply Subtype.ext
    exact congrArg (fun x : Σ B : InvariantSubspaces (fixedQuotientMap g),
      InvariantFibre N B.val ↦ x.2.val) h
  calc
    Nat.card (InvariantSubspaces g) ≤
        Nat.card (Σ B : InvariantSubspaces (fixedQuotientMap g), InvariantFibre N B.val) :=
      Nat.card_le_card_of_injective e he
    _ = ∑ B : InvariantSubspaces (fixedQuotientMap g), Nat.card (InvariantFibre N B.val) :=
      Nat.card_sigma
    _ ≤ ∑ _B : InvariantSubspaces (fixedQuotientMap g),
        binarySubspaceCount (finrank (ZMod 2) F) :=
      Finset.sum_le_sum fun B _ ↦ invariantFibre_card_le N B.val
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]

end SymmetricSubgroupAsymptotics
