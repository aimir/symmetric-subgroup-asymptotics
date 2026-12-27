module

public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Homomorphisms to `C_2` and binary images

Let `ρ : K → 𝔽₂^R` be a homomorphism. Its image `V` is a subspace, so it has as many linear
functionals as elements, and each functional composed with `ρ` is a homomorphism `K → C_2`.
So `K` has at least `|V|` homomorphisms to `C_2` (`card_range_le_card_hom`). The order weight
uses this to pay a factor `|V|` with the graphs of these homomorphisms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics.OrderMoments

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A subgroup of `𝔽₂^R`, as a subspace. -/
def binarySubspaceOf {R : ℕ} (V : Subgroup (Multiplicative (Fin R → ZMod 2))) :
    Submodule (ZMod 2) (Fin R → ZMod 2) :=
  AddSubgroup.toZModSubmodule 2 (Subgroup.toAddSubgroup' V)

theorem mem_binarySubspaceOf {R : ℕ} (V : Subgroup (Multiplicative (Fin R → ZMod 2)))
    (x : Fin R → ZMod 2) : x ∈ binarySubspaceOf V ↔ Multiplicative.ofAdd x ∈ V :=
  Iff.rfl

/-- The subspace has the order of the subgroup. -/
def binarySubspaceOfEquiv {R : ℕ} (V : Subgroup (Multiplicative (Fin R → ZMod 2))) :
    binarySubspaceOf V ≃ V where
  toFun x := ⟨Multiplicative.ofAdd x.1, (mem_binarySubspaceOf V x.1).mp x.2⟩
  invFun x := ⟨x.1.toAdd, (mem_binarySubspaceOf V _).mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A finite-dimensional space over `ZMod 2` has as many functionals as elements. -/
theorem card_dual_eq {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Module.Finite (ZMod 2) W] :
    Nat.card (Module.Dual (ZMod 2) W) = Nat.card W := by
  haveI : Module.Free (ZMod 2) W := Module.Free.of_divisionRing (ZMod 2) W
  let b := Module.finBasis (ZMod 2) W
  rw [Nat.card_congr b.dualBasis.equivFun.toEquiv, Nat.card_congr b.equivFun.toEquiv]

/-- The homomorphism `K → C_2` of a functional on the image of `ρ`. -/
def dualHom {K : Type*} [Group K] {R : ℕ} (ρ : K →* Multiplicative (Fin R → ZMod 2))
    (f : Module.Dual (ZMod 2) (binarySubspaceOf ρ.range)) : K →* Multiplicative (ZMod 2) where
  toFun k := Multiplicative.ofAdd (f ⟨(ρ k).toAdd, (mem_binarySubspaceOf _ _).mpr ⟨k, rfl⟩⟩)
  map_one' := by
    have h : (⟨(ρ 1).toAdd, (mem_binarySubspaceOf _ _).mpr ⟨1, rfl⟩⟩ :
        binarySubspaceOf ρ.range) = 0 := by
      apply Subtype.ext
      simp
    rw [h, map_zero]
    rfl
  map_mul' a b := by
    have h : (⟨(ρ (a * b)).toAdd, (mem_binarySubspaceOf _ _).mpr ⟨a * b, rfl⟩⟩ :
        binarySubspaceOf ρ.range) =
        ⟨(ρ a).toAdd, (mem_binarySubspaceOf _ _).mpr ⟨a, rfl⟩⟩ +
          ⟨(ρ b).toAdd, (mem_binarySubspaceOf _ _).mpr ⟨b, rfl⟩⟩ := by
      apply Subtype.ext
      simp [map_mul]
    rw [h, map_add]
    rfl

theorem dualHom_injective {K : Type*} [Group K] {R : ℕ}
    (ρ : K →* Multiplicative (Fin R → ZMod 2)) : Function.Injective (dualHom ρ) := by
  intro f g hfg
  apply LinearMap.ext
  rintro ⟨x, hx⟩
  obtain ⟨k, hk⟩ := (mem_binarySubspaceOf _ _).mp hx
  have h := congrArg (fun φ : K →* Multiplicative (ZMod 2) => (φ k).toAdd) hfg
  have he : (⟨x, hx⟩ : binarySubspaceOf ρ.range) =
      ⟨(ρ k).toAdd, (mem_binarySubspaceOf _ _).mpr ⟨k, rfl⟩⟩ := by
    apply Subtype.ext
    change x = (ρ k).toAdd
    rw [hk]
    rfl
  rw [he]
  exact h

/-- A group has at least as many homomorphisms to `C_2` as any binary image has elements. -/
theorem card_range_le_card_hom {K : Type*} [Group K] [Finite K] {R : ℕ}
    (ρ : K →* Multiplicative (Fin R → ZMod 2)) :
    Nat.card ρ.range ≤ Nat.card (K →* Multiplicative (ZMod 2)) := by
  haveI : Finite (K →* Multiplicative (ZMod 2)) :=
    Finite.of_injective (fun φ : K →* Multiplicative (ZMod 2) => (φ : K → Multiplicative (ZMod 2)))
      DFunLike.coe_injective
  rw [← Nat.card_congr (binarySubspaceOfEquiv ρ.range), ← card_dual_eq]
  exact Nat.card_le_card_of_injective (dualHom ρ) (dualHom_injective ρ)

end SymmetricSubgroupAsymptotics.OrderMoments
