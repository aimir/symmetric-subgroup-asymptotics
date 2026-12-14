import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Held.HeldNumericalData8330
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Held.HeldOriginalNativeOfSimple
import SymmetricSubgroupAsymptotics.SimpleGroups.ActualSporadicNumericalTransport

/-! Closed numerical payload for the literal old He presentation.
All native action/order/outer facts are proved upstream inputs, and the
original/native equivalence is exact. The shared native MulOneClass keeps
composition elaboration bounded without changing the canonical group. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.HeldNumerical8330
open PrimitiveSocleRawStructure

attribute [local irreducible] CFSG.Models.Presentations.He.relators
  HeldOriginalNativeOfSimple.equiv
  HeldNumericalData8330.rho CFSG.Sporadic.HeldB.heEquivP

-- Native He is Units of this seed monoid. Its canonical group law is
-- retained; only needless matrix/string reduction during composition is
-- blocked locally. No carrier, seed, or group-instance replacement occurs.
attribute [local irreducible] CFSG.Blueprint.NativeSporadic.seedMonoid
  CFSG.Blueprint.NativeSporadic.decode CFSG.Blueprint.NativeSporadic.HeSeed1
  CFSG.Blueprint.NativeSporadic.HeSeed2


private def nativeRho : CFSG.Blueprint.NativeSporadic.He →* Equiv.Perm (Fin 8330) :=
  HeldNumericalData8330.rho
private theorem nativeRho_injective : Function.Injective nativeRho :=
  HeldNumericalData8330.rho_injective
private theorem nativeSquare : 8330 ^ 2 < Nat.card CFSG.Blueprint.NativeSporadic.He :=
  HeldNumericalData8330.degree_square_lt_card
private theorem nativeOuter : Nat.card
    (CFSG.ComponentClassification.OuterAutomorphisms.Outer CFSG.Blueprint.NativeSporadic.He) ≤ 2 :=
  HeldNumericalData8330.outer_card_le_two

/-- The actual native input specialization, with an abstract source. -/
theorem polymorphic_bounds {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (e : G ≃* CFSG.Blueprint.NativeSporadic.He) (hn : ¬IsMulCommutative G)
    (ell : ℕ) (hell : LeastProperIndex G ell) :
    ell ^ 2 < Nat.card G ∧ SufficientOuterOrderBudget ell (Nat.card (Outer G)) := by
  let nativeMulOne : MulOneClass CFSG.Blueprint.NativeSporadic.He := inferInstance
  let sourceHom : G →* CFSG.Blueprint.NativeSporadic.He :=
    @MulEquiv.toMonoidHom G CFSG.Blueprint.NativeSporadic.He
      (inferInstance : MulOneClass G) nativeMulOne e
  let sourceRho : G →* Equiv.Perm (Fin 8330) :=
    @MonoidHom.comp G CFSG.Blueprint.NativeSporadic.He (Equiv.Perm (Fin 8330))
      (inferInstance : MulOne G) nativeMulOne.toMulOne
      (inferInstance : MulOne (Equiv.Perm (Fin 8330))) nativeRho sourceHom
  have sourceRho_injective : Function.Injective sourceRho :=
    nativeRho_injective.comp e.injective
  have hindex : ell ≤ 8330 := LeastProperIndexPermutationBound.le_degree
    8330 sourceRho sourceRho_injective ell hell
  have hcard : 8330 ^ 2 < Nat.card G := by
    rw [Nat.card_congr e.toEquiv]
    exact nativeSquare
  have houter : Nat.card (Outer G) ≤ 2 :=
    ActualSporadicNumericalTransport.outer_card_le_two
      (G := G) (H := CFSG.Blueprint.NativeSporadic.He) e nativeOuter
  have hbudget : SufficientOuterOrderBudget ell (Nat.card (Outer G)) :=
    ActualSporadicNumericalTransport.outer_budget_of_le_two hn houter ell hell
  exact ⟨(Nat.pow_le_pow_left hindex 2).trans_lt hcard, hbudget⟩

end SymmetricSubgroupAsymptotics.HeldNumerical8330
