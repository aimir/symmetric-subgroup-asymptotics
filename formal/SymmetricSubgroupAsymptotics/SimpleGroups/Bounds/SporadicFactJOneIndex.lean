import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.JankoOneNumerical266

/-! The least-index hypothesis for J1. Our presented model of J1 acts on 266 points with a
point that the first generator moves (`CFSGJankoOnePerm266MinimumIndex`), so its least proper
index is at most 266 and 266² < 175560 = |J1|; AxiomMath's |Out J1| = 1 gives the outer bound. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses
open PrimitiveSocleRawStructure

theorem indexBounds_j1 : IndexBounds .j1 := by
  intro _ _ hn ell hell
  letI : Finite CFSG.Models.Presentations.J1.Model :=
    inferInstanceAs (Finite ((CFSG.Index.sporadic .j1).Model))
  letI : IsSimpleGroup CFSG.Models.Presentations.J1.Model :=
    inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .j1).Model))
  exact JankoOneNumerical266.bounds hn ell hell

end SymmetricSubgroupAsymptotics.SporadicHypotheses
