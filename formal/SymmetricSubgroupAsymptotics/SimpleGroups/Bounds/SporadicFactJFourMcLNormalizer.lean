import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.JankoFourMcLSylowNormalizerRows

/-! The normalizer-pair hypothesis for J4, at the prime 11, and for McL, at the prime 5. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses

theorem normalizerPair_j4 : NormalizerPair .j4 := by
  intro _ _ _
  exact ⟨11, JankoFourMcLSylowNormalizerRows.j4⟩

theorem normalizerPair_mcl : NormalizerPair .mcl := by
  intro _ _ _
  exact ⟨5, JankoFourMcLSylowNormalizerRows.mcl⟩

end SymmetricSubgroupAsymptotics.SporadicHypotheses
