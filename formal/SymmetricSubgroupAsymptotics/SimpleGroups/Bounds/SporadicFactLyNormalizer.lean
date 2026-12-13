import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyOriginalNormalizerTwo

/-! The normalizer-pair hypothesis for Ly, at the prime 2 (`LyOriginalNormalizerTwo`). -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses

theorem normalizerPair_ly : NormalizerPair .ly := by
  intro _ _ _
  letI : Finite CFSG.Models.MatrixGroups.Ly.Model :=
    inferInstanceAs (Finite ((CFSG.Index.sporadic .ly).Model))
  exact ⟨2, LyOriginalNormalizerTwo.original⟩

end SymmetricSubgroupAsymptotics.SporadicHypotheses
