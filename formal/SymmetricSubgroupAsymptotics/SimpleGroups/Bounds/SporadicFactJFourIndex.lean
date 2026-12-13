import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.JankoFourUpstreamNumericalBounds

/-! The least-index hypothesis for J4. AxiomMath's matrix group J4 has a subgroup `Hj` of index
173067389, and `|Out J4| = 1` (`JankoFourUpstreamNumericalBounds`). -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses

theorem indexBounds_j4 : IndexBounds .j4 := by
  intro _ _ hn ell hell
  letI : Finite CFSG.Models.Presentations.J4.Model :=
    inferInstanceAs (Finite ((CFSG.Index.sporadic .j4).Model))
  letI : IsSimpleGroup CFSG.Models.Presentations.J4.Model :=
    inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .j4).Model))
  exact JankoFourUpstreamNumericalBounds.numerical_bounds hn ell hell

end SymmetricSubgroupAsymptotics.SporadicHypotheses
