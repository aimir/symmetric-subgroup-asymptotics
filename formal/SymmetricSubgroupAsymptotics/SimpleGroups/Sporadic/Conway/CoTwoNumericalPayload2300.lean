import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CoTwoNumericalData2300
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CoTwoOriginalNativeEquivalenceOfSimple
import SymmetricSubgroupAsymptotics.SimpleGroups.ActualSporadicNumericalTransport

/-! Closed numerical payload for the literal old Co2 presentation.
All native action/order/outer facts are proved upstream inputs, and the
original/native equivalence is exact. The shared native MulOneClass keeps
composition elaboration bounded without changing the canonical group. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CoTwoNumericalPayload2300
open PrimitiveSocleRawStructure

attribute [local irreducible] CFSG.Models.Presentations.Co2.relators
  CoTwoOriginalNativeEquivalenceOfSimple.equiv
  CoTwoNumericalData2300.rho CFSG.Sporadic.Co2Cert.co2PermEquiv

-- Native Co2 is Units of this seed monoid. Its canonical group law is
-- retained; only needless matrix/string reduction during composition is
-- blocked locally. No carrier, seed, or group-instance replacement occurs.
attribute [local irreducible] CFSG.Blueprint.NativeSporadic.seedMonoid
  CFSG.Blueprint.NativeSporadic.decode CFSG.Blueprint.NativeSporadic.Co2Seed1
  CFSG.Blueprint.NativeSporadic.Co2Seed2


private def nativeRho : CFSG.Blueprint.NativeSporadic.Co2 →* Equiv.Perm (Fin 2300) :=
  CoTwoNumericalData2300.rho
private theorem nativeRho_injective : Function.Injective nativeRho :=
  CoTwoNumericalData2300.rho_injective
private theorem nativeSquare : 2300 ^ 2 < Nat.card CFSG.Blueprint.NativeSporadic.Co2 :=
  CoTwoNumericalData2300.degree_square_lt_card
private theorem nativeOuter : Nat.card
    (CFSG.ComponentClassification.OuterAutomorphisms.Outer CFSG.Blueprint.NativeSporadic.Co2) ≤ 2 :=
  CoTwoNumericalData2300.outer_card_le_two

/-- The actual native input specialization, with an abstract source. -/
theorem polymorphic_bounds {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (e : G ≃* CFSG.Blueprint.NativeSporadic.Co2) (hn : ¬IsMulCommutative G)
    (ell : ℕ) (hell : LeastProperIndex G ell) :
    ell ^ 2 < Nat.card G ∧ SufficientOuterOrderBudget ell (Nat.card (Outer G)) := by
  let nativeMulOne : MulOneClass CFSG.Blueprint.NativeSporadic.Co2 := inferInstance
  let sourceHom : G →* CFSG.Blueprint.NativeSporadic.Co2 :=
    @MulEquiv.toMonoidHom G CFSG.Blueprint.NativeSporadic.Co2
      (inferInstance : MulOneClass G) nativeMulOne e
  let sourceRho : G →* Equiv.Perm (Fin 2300) :=
    @MonoidHom.comp G CFSG.Blueprint.NativeSporadic.Co2 (Equiv.Perm (Fin 2300))
      (inferInstance : MulOne G) nativeMulOne.toMulOne
      (inferInstance : MulOne (Equiv.Perm (Fin 2300))) nativeRho sourceHom
  have sourceRho_injective : Function.Injective sourceRho :=
    nativeRho_injective.comp e.injective
  have hindex : ell ≤ 2300 := LeastProperIndexPermutationBound.le_degree
    2300 sourceRho sourceRho_injective ell hell
  have hcard : 2300 ^ 2 < Nat.card G := by
    rw [Nat.card_congr e.toEquiv]
    exact nativeSquare
  have houter : Nat.card (Outer G) ≤ 2 :=
    ActualSporadicNumericalTransport.outer_card_le_two
      (G := G) (H := CFSG.Blueprint.NativeSporadic.Co2) e nativeOuter
  have hbudget : SufficientOuterOrderBudget ell (Nat.card (Outer G)) :=
    ActualSporadicNumericalTransport.outer_budget_of_le_two hn houter ell hell
  exact ⟨(Nat.pow_le_pow_left hindex 2).trans_lt hcard, hbudget⟩

end SymmetricSubgroupAsymptotics.CoTwoNumericalPayload2300
