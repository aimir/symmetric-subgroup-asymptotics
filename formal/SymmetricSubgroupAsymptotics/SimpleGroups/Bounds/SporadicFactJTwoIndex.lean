import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.J2NumericalPayload315

/-! The least-index hypothesis for J2. AxiomMath's J2 acts faithfully on 315 points and
|Out J2| ≤ 2 (`J2NumericalData315`); our presented model of J2 is isomorphic to it once it is
simple (`J2OriginalNativeEquivalence`). -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses
open PrimitiveSocleRawStructure

abbrev OldJ2 := CFSG.Models.Presentations.J2.Model

theorem j2_model_bounds [Finite OldJ2] [IsSimpleGroup OldJ2] (hn : ¬IsMulCommutative OldJ2)
    (ell : ℕ) (hell : LeastProperIndex OldJ2 ell) :
    ell ^ 2 < Nat.card OldJ2 ∧ SufficientOuterOrderBudget ell (Nat.card (Outer OldJ2)) :=
  @J2NumericalPayload315.polymorphic_bounds OldJ2 inferInstance inferInstance
    inferInstance J2OriginalNativeEquivalence.oldEquivNative hn ell hell

theorem indexBounds_j2 : IndexBounds .j2 := by
  intro _ _ hn ell hell
  letI : Finite OldJ2 := inferInstanceAs (Finite ((CFSG.Index.sporadic .j2).Model))
  letI : IsSimpleGroup OldJ2 :=
    inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .j2).Model))
  exact j2_model_bounds hn ell hell

end SymmetricSubgroupAsymptotics.SporadicHypotheses
