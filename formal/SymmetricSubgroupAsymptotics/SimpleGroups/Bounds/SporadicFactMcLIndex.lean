import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.McLaughlin.McLaughlinNumericalViaPairCounts

/-! The least-index hypothesis for McL. AxiomMath's McL acts faithfully on 275 points and
|Out McL| ≤ 2 (`McLaughlinNumericalData275`); our presented model of McL is isomorphic to it
once it is simple (`McLaughlinOriginalNativeOfSimple`). -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses
open PrimitiveSocleRawStructure

abbrev OldMcL := CFSG.Models.Presentations.McL.Model

theorem mcl_model_bounds [Finite OldMcL] [IsSimpleGroup OldMcL] (hn : ¬IsMulCommutative OldMcL)
    (ell : ℕ) (hell : LeastProperIndex OldMcL ell) :
    ell ^ 2 < Nat.card OldMcL ∧ SufficientOuterOrderBudget ell (Nat.card (Outer OldMcL)) :=
  @McLaughlinNumericalViaPairCounts.polymorphic_bounds OldMcL inferInstance inferInstance
    inferInstance McLaughlinOriginalNativeOfSimple.equiv hn ell hell

theorem indexBounds_mcl : IndexBounds .mcl := by
  intro _ _ hn ell hell
  letI : Finite OldMcL := inferInstanceAs (Finite ((CFSG.Index.sporadic .mcl).Model))
  letI : IsSimpleGroup OldMcL :=
    inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .mcl).Model))
  exact mcl_model_bounds hn ell hell

end SymmetricSubgroupAsymptotics.SporadicHypotheses
