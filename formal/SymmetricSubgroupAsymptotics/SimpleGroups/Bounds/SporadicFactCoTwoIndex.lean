import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CoTwoNumericalPayload2300

/-! The least-index hypothesis for Co2. AxiomMath's Co2 acts faithfully on 2300 points and all
its automorphisms are inner (`CoTwoNumericalData2300`); our presented model of Co2 is
isomorphic to it once it is simple (`CoTwoOriginalNativeEquivalenceOfSimple`). -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses
open PrimitiveSocleRawStructure

abbrev OldCo2 := CFSG.Models.Presentations.Co2.Model

theorem co2_model_bounds [Finite OldCo2] [IsSimpleGroup OldCo2] (hn : ¬IsMulCommutative OldCo2)
    (ell : ℕ) (hell : LeastProperIndex OldCo2 ell) :
    ell ^ 2 < Nat.card OldCo2 ∧ SufficientOuterOrderBudget ell (Nat.card (Outer OldCo2)) :=
  @CoTwoNumericalPayload2300.polymorphic_bounds OldCo2 inferInstance inferInstance
    inferInstance CoTwoOriginalNativeEquivalenceOfSimple.equiv hn ell hell

theorem indexBounds_co2 : IndexBounds .co2 := by
  intro _ _ hn ell hell
  letI : Finite OldCo2 := inferInstanceAs (Finite ((CFSG.Index.sporadic .co2).Model))
  letI : IsSimpleGroup OldCo2 :=
    inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .co2).Model))
  exact co2_model_bounds hn ell hell

end SymmetricSubgroupAsymptotics.SporadicHypotheses
