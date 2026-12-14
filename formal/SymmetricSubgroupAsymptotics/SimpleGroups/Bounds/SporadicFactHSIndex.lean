import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HigmanSims.CFSGHigmanSimsNumericalT1Reduction

/-! The least-index hypothesis for HS, from `CFSGReduction.higmanSims_modelBounds`: a faithful
action of degree 3850 gives `ℓ² < |HS|`, and `|Out HS| ≤ 2` gives the outer-order budget. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses

theorem indexBounds_hs : IndexBounds .hs := by
  intro _ _ hn
  letI : Finite CFSG.Models.Presentations.HS.Model :=
    inferInstanceAs (Finite ((CFSG.Index.sporadic .hs).Model))
  letI : IsSimpleGroup CFSG.Models.Presentations.HS.Model :=
    inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .hs).Model))
  exact CFSGReduction.higmanSims_modelBounds hn

end SymmetricSubgroupAsymptotics.SporadicHypotheses
