import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.Fi23NumericalLargeSubgroup

/-! The least-index hypothesis for Fi23, from `Fi23NumericalLargeSubgroup`. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses

theorem indexBounds_fi23 : IndexBounds .fi23 := by
  intro _ _ hn ell hell
  letI : Finite CFSG.Models.Fischer23 :=
    inferInstanceAs (Finite ((CFSG.Index.sporadic .fi23).Model))
  letI : IsSimpleGroup CFSG.Models.Fischer23 :=
    inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .fi23).Model))
  exact Fi23NumericalLargeSubgroup.bounds hn ell hell

end SymmetricSubgroupAsymptotics.SporadicHypotheses
