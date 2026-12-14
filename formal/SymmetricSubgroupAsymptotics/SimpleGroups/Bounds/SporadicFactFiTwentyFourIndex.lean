import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.Fi24NumericalLargeSubgroup

/-! The least-index hypothesis for Fi24', from `Fi24NumericalLargeSubgroup`: a proper subgroup
`lvl 1` with `|Fi24'| < |lvl 1|²`, and `|Aut Fi24'| = 2 |Fi24'|` from Fi24 acting by
conjugation. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses

theorem indexBounds_fi24Prime : IndexBounds .fi24Prime := by
  intro _ _ hn ell hell
  letI : Finite CFSG.Models.Fischer24Prime :=
    inferInstanceAs (Finite ((CFSG.Index.sporadic .fi24Prime).Model))
  letI : IsSimpleGroup CFSG.Models.Fischer24Prime :=
    inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .fi24Prime).Model))
  exact Fi24NumericalLargeSubgroup.bounds hn ell hell

end SymmetricSubgroupAsymptotics.SporadicHypotheses
