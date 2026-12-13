import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONanNumericalViaOuterFour

/-! The least-index hypothesis for O'N. Our matrix model of O'N acts faithfully on 245520
points (`ONanIndexSquareFromCheckedOrbit`), and AxiomMath's `|Out O'N|` divides 4, which is
within the outer-order budget (`ONanNumericalViaOuterFour`). -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses

theorem indexBounds_onan : IndexBounds .onan := by
  intro _ _ hn ell hell
  letI : Finite CFSG.Models.MatrixGroups.ON.Model :=
    inferInstanceAs (Finite ((CFSG.Index.sporadic .onan).Model))
  letI : IsSimpleGroup CFSG.Models.MatrixGroups.ON.Model :=
    inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .onan).Model))
  exact ONanNumericalViaOuterFour.numerical_bounds hn ell hell

end SymmetricSubgroupAsymptotics.SporadicHypotheses
