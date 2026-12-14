import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Held.HeldNumerical8330

/-! The least-index hypothesis for He. AxiomMath's He acts faithfully on 8330 points and
|Out He| ≤ 2 (`HeldNumericalData8330`); our presented model of He is isomorphic to it once it
is simple (`HeldOriginalNativeOfSimple`). -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses
open PrimitiveSocleRawStructure

abbrev OldHe := CFSG.Models.Presentations.He.Model

theorem he_model_bounds [Finite OldHe] [IsSimpleGroup OldHe] (hn : ¬IsMulCommutative OldHe)
    (ell : ℕ) (hell : LeastProperIndex OldHe ell) :
    ell ^ 2 < Nat.card OldHe ∧ SufficientOuterOrderBudget ell (Nat.card (Outer OldHe)) :=
  @HeldNumerical8330.polymorphic_bounds OldHe inferInstance inferInstance
    inferInstance HeldOriginalNativeOfSimple.equiv hn ell hell

theorem indexBounds_he : IndexBounds .he := by
  intro _ _ hn ell hell
  letI : Finite OldHe := inferInstanceAs (Finite ((CFSG.Index.sporadic .he).Model))
  letI : IsSimpleGroup OldHe :=
    inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .he).Model))
  exact he_model_bounds hn ell hell

end SymmetricSubgroupAsymptotics.SporadicHypotheses
