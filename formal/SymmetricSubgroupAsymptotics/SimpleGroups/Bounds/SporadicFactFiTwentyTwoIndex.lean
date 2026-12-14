import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.Fi22NumericalLargeSubgroup

/-! The least-index hypothesis for Fi22, from `Fi22NumericalLargeSubgroup`: a proper subgroup
`lvl 1` with `|Fi22| < |lvl 1|²`, and `|Aut Fi22| ≤ 2 |Fi22|` from the graph automorphisms. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses

theorem indexBounds_fi22 : IndexBounds .fi22 := by
  intro _ _ hn ell hell
  letI : Finite CFSG.Models.Fischer22 :=
    inferInstanceAs (Finite ((CFSG.Index.sporadic .fi22).Model))
  letI : IsSimpleGroup CFSG.Models.Fischer22 :=
    inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .fi22).Model))
  exact Fi22NumericalLargeSubgroup.bounds hn ell hell

end SymmetricSubgroupAsymptotics.SporadicHypotheses
