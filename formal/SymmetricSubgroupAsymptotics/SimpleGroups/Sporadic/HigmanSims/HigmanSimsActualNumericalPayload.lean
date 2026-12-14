import SymmetricSubgroupAsymptotics.SimpleGroups.UpstreamHigmanSimsNumericalData
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HigmanSims.HigmanSimsActualNativeEquivalenceLegacy
import SymmetricSubgroupAsymptotics.SimpleGroups.ActualSporadicNumericalTransport

/-! Closed numerical payload for the literal old HS presentation.
All native action/order/outer facts are proved upstream inputs, and the
original/native equivalence is exact. The shared native MulOneClass keeps
composition elaboration bounded without changing the canonical group. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.HigmanSimsActualNumericalPayload
open PrimitiveSocleRawStructure

attribute [local irreducible] CFSG.Models.Presentations.HS.relators
  HigmanSimsActualNativeEquivalenceLegacy.equiv
  UpstreamHigmanSimsNumericalData.rho CFSG.Sporadic.Schreier.hsPermEquiv

-- Native HS is Units of this seed monoid. Its canonical group law is
-- retained; only needless matrix/string reduction during composition is
-- blocked locally. No carrier, seed, or group-instance replacement occurs.
attribute [local irreducible] CFSG.Blueprint.NativeSporadic.seedMonoid
  CFSG.Blueprint.NativeSporadic.decode CFSG.Blueprint.NativeSporadic.HSSeed1
  CFSG.Blueprint.NativeSporadic.HSSeed2

def Model := CFSG.Models.Presentations.HS.Model
private def modelGroup : Group Model := by
  unfold Model
  infer_instance
attribute [local instance] modelGroup
private def actualEquiv : Model ≃* CFSG.Blueprint.NativeSporadic.HS :=
  HigmanSimsActualNativeEquivalenceLegacy.equiv
attribute [local irreducible] Model actualEquiv

private def nativeRho : CFSG.Blueprint.NativeSporadic.HS →* Equiv.Perm (Fin 3850) :=
  UpstreamHigmanSimsNumericalData.rho
private theorem nativeRho_injective : Function.Injective nativeRho :=
  UpstreamHigmanSimsNumericalData.rho_injective
private theorem nativeSquare : 3850 ^ 2 < Nat.card CFSG.Blueprint.NativeSporadic.HS :=
  UpstreamHigmanSimsNumericalData.degree_square_lt_card
private theorem nativeOuter : Nat.card
    (CFSG.ComponentClassification.OuterAutomorphisms.Outer CFSG.Blueprint.NativeSporadic.HS) ≤ 2 :=
  UpstreamHigmanSimsNumericalData.outer_card_le_two

/-- The actual native input specialization, with an abstract source. -/
theorem polymorphic_bounds {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (e : G ≃* CFSG.Blueprint.NativeSporadic.HS) (hn : ¬IsMulCommutative G)
    (ell : ℕ) (hell : LeastProperIndex G ell) :
    ell ^ 2 < Nat.card G ∧ SufficientOuterOrderBudget ell (Nat.card (Outer G)) := by
  let nativeMulOne : MulOneClass CFSG.Blueprint.NativeSporadic.HS := inferInstance
  let sourceHom : G →* CFSG.Blueprint.NativeSporadic.HS :=
    @MulEquiv.toMonoidHom G CFSG.Blueprint.NativeSporadic.HS
      (inferInstance : MulOneClass G) nativeMulOne e
  let sourceRho : G →* Equiv.Perm (Fin 3850) :=
    @MonoidHom.comp G CFSG.Blueprint.NativeSporadic.HS (Equiv.Perm (Fin 3850))
      (inferInstance : MulOne G) nativeMulOne.toMulOne
      (inferInstance : MulOne (Equiv.Perm (Fin 3850))) nativeRho sourceHom
  have sourceRho_injective : Function.Injective sourceRho :=
    nativeRho_injective.comp e.injective
  have hindex : ell ≤ 3850 := LeastProperIndexPermutationBound.le_degree
    3850 sourceRho sourceRho_injective ell hell
  have hcard : 3850 ^ 2 < Nat.card G := by
    rw [Nat.card_congr e.toEquiv]
    exact nativeSquare
  have houter : Nat.card (Outer G) ≤ 2 :=
    ActualSporadicNumericalTransport.outer_card_le_two
      (G := G) (H := CFSG.Blueprint.NativeSporadic.HS) e nativeOuter
  have hbudget : SufficientOuterOrderBudget ell (Nat.card (Outer G)) :=
    ActualSporadicNumericalTransport.outer_budget_of_le_two hn houter ell hell
  exact ⟨(Nat.pow_le_pow_left hindex 2).trans_lt hcard, hbudget⟩

/-- Only this final application mentions the sealed original carrier. -/
theorem bounds [Finite Model] [IsSimpleGroup Model]
    (hn : ¬IsMulCommutative Model) (ell : ℕ) (hell : LeastProperIndex Model ell) :
    ell ^ 2 < Nat.card Model ∧ SufficientOuterOrderBudget ell (Nat.card (Outer Model)) := by
  exact polymorphic_bounds actualEquiv hn ell hell

end SymmetricSubgroupAsymptotics.HigmanSimsActualNumericalPayload
