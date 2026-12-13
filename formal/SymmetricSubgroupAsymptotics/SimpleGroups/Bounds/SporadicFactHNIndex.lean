import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNActualNumericalPayload

/-! The least-index hypothesis for HN, from `HNActualNumericalPayload.bounds`: a subgroup
isomorphic to A12 gives `ℓ² < |HN|`, and `|Out HN| = 2` gives the outer-order budget. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses

theorem indexBounds_hn : IndexBounds .hn := by
  intro _ _ hn ell hell
  letI : Finite CFSG.Models.MatrixGroups.HN.Model :=
    inferInstanceAs (Finite ((CFSG.Index.sporadic .hn).Model))
  letI : IsSimpleGroup CFSG.Models.MatrixGroups.HN.Model :=
    inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .hn).Model))
  exact HNActualNumericalPayload.bounds hn ell hell

end SymmetricSubgroupAsymptotics.SporadicHypotheses
