import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.JankoThreeSylowNormalizerRow

/-! The normalizer-pair hypothesis for J3, at the prime 3. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses

theorem normalizerPair_j3 : NormalizerPair .j3 := by
  intro _ _ _
  exact ⟨3, JankoThreeSylowNormalizerRow.j3⟩

end SymmetricSubgroupAsymptotics.SporadicHypotheses
