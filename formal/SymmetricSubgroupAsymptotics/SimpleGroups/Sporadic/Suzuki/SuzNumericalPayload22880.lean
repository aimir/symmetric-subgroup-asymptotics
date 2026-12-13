import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Suzuki.SuzNumericalData22880
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Suzuki.SuzCheckedRowSeedUnitsEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.ActualSporadicNumericalTransport

/-! Closed numerical payload for the literal old Suz matrix model.
All native action/order/outer facts are proved upstream inputs, and the
original/native equivalence is exact. The shared native MulOneClass keeps
composition elaboration bounded without changing the canonical group. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SuzNumericalPayload22880
open PrimitiveSocleRawStructure

attribute [local irreducible] SuzCheckedRowSeedUnitsEquivalence.nativeToOld
  SuzNumericalData22880.rho CFSG.Sporadic.SuzOddCore.suzEquivP

-- Native Suz is Units of this seed monoid. Its canonical group law is
-- retained; only needless matrix/string reduction during composition is
-- blocked locally. No carrier, seed, or group-instance replacement occurs.
attribute [local irreducible] CFSG.Blueprint.NativeSporadic.seedMonoid
  CFSG.Blueprint.NativeSporadic.decode CFSG.Blueprint.NativeSporadic.SuzSeed1
  CFSG.Blueprint.NativeSporadic.SuzSeed2


private def nativeRho : CFSG.Blueprint.NativeSporadic.Suz →* Equiv.Perm (Fin 22880) :=
  SuzNumericalData22880.rho
private theorem nativeRho_injective : Function.Injective nativeRho :=
  SuzNumericalData22880.rho_injective
private theorem nativeSquare : 22880 ^ 2 < Nat.card CFSG.Blueprint.NativeSporadic.Suz :=
  SuzNumericalData22880.degree_square_lt_card
private theorem nativeOuter : Nat.card
    (CFSG.ComponentClassification.OuterAutomorphisms.Outer CFSG.Blueprint.NativeSporadic.Suz) ≤ 2 :=
  SuzNumericalData22880.outer_card_le_two

/-- The actual native input specialization, with an abstract source. -/
theorem polymorphic_bounds {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (e : G ≃* CFSG.Blueprint.NativeSporadic.Suz) (hn : ¬IsMulCommutative G)
    (ell : ℕ) (hell : LeastProperIndex G ell) :
    ell ^ 2 < Nat.card G ∧ SufficientOuterOrderBudget ell (Nat.card (Outer G)) := by
  let nativeMulOne : MulOneClass CFSG.Blueprint.NativeSporadic.Suz := inferInstance
  let sourceHom : G →* CFSG.Blueprint.NativeSporadic.Suz :=
    @MulEquiv.toMonoidHom G CFSG.Blueprint.NativeSporadic.Suz
      (inferInstance : MulOneClass G) nativeMulOne e
  let sourceRho : G →* Equiv.Perm (Fin 22880) :=
    @MonoidHom.comp G CFSG.Blueprint.NativeSporadic.Suz (Equiv.Perm (Fin 22880))
      (inferInstance : MulOne G) nativeMulOne.toMulOne
      (inferInstance : MulOne (Equiv.Perm (Fin 22880))) nativeRho sourceHom
  have sourceRho_injective : Function.Injective sourceRho :=
    nativeRho_injective.comp e.injective
  have hindex : ell ≤ 22880 := LeastProperIndexPermutationBound.le_degree
    22880 sourceRho sourceRho_injective ell hell
  have hcard : 22880 ^ 2 < Nat.card G := by
    rw [Nat.card_congr e.toEquiv]
    exact nativeSquare
  have houter : Nat.card (Outer G) ≤ 2 :=
    ActualSporadicNumericalTransport.outer_card_le_two
      (G := G) (H := CFSG.Blueprint.NativeSporadic.Suz) e nativeOuter
  have hbudget : SufficientOuterOrderBudget ell (Nat.card (Outer G)) :=
    ActualSporadicNumericalTransport.outer_budget_of_le_two hn houter ell hell
  exact ⟨(Nat.pow_le_pow_left hindex 2).trans_lt hcard, hbudget⟩

end SymmetricSubgroupAsymptotics.SuzNumericalPayload22880
