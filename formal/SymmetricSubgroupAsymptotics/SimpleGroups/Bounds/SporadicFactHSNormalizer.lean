import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HigmanSims.HSFiveOriginalNormalizerInstallation

/-! The normalizer-pair hypothesis for HS, at the prime 5. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses

theorem normalizerPair_hs : NormalizerPair .hs := by
  intro _ _ _
  exact ⟨5, HSFiveOriginalNormalizerInstallation.original_model⟩

end SymmetricSubgroupAsymptotics.SporadicHypotheses
