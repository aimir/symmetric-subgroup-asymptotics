import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Held.HeldSevenOriginalNormalizer

/-! The normalizer-pair hypothesis for He, at the prime 7: the Sylow 7-normalizer has order
6174 and is soluble, and it generates He with one conjugate. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses

theorem normalizerPair_he : NormalizerPair .he := by
  intro _ _ _
  exact ⟨7, HeldSevenOriginalNormalizer.original⟩

end SymmetricSubgroupAsymptotics.SporadicHypotheses
