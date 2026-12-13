import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.JankoThreeNumericalPayload6156

/-! The least-index hypothesis for J3. AxiomMath's J3 acts faithfully on 6156 points and
|Out J3| ≤ 2 (`JankoThreeNumericalData6156`); our presented model of J3 is isomorphic to it
(`JankoThreeOriginalNativeEquivalence`). -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses
open PrimitiveSocleRawStructure

abbrev OldJ3 := CFSG.Models.Presentations.J3.Model

theorem j3_model_bounds [Finite OldJ3] [IsSimpleGroup OldJ3] (hn : ¬IsMulCommutative OldJ3)
    (ell : ℕ) (hell : LeastProperIndex OldJ3 ell) :
    ell ^ 2 < Nat.card OldJ3 ∧ SufficientOuterOrderBudget ell (Nat.card (Outer OldJ3)) :=
  @JankoThreeNumericalPayload6156.polymorphic_bounds OldJ3 inferInstance inferInstance
    inferInstance JankoThreeOriginalNativeEquivalence.equiv hn ell hell

theorem indexBounds_j3 : IndexBounds .j3 := by
  intro _ _ hn ell hell
  letI : Finite OldJ3 := inferInstanceAs (Finite ((CFSG.Index.sporadic .j3).Model))
  letI : IsSimpleGroup OldJ3 :=
    inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .j3).Model))
  exact j3_model_bounds hn ell hell

end SymmetricSubgroupAsymptotics.SporadicHypotheses
