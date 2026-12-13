import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co1OriginalNormalizerTwo

/-! The normalizer-pair hypothesis for Co1, at the prime 2 (`Co1OriginalNormalizerTwo`). -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses

theorem normalizerPair_co1 : NormalizerPair .co1 := by
  intro _ _ _
  letI : Finite CFSG.Models.MatrixGroups.Co1.Model :=
    inferInstanceAs (Finite ((CFSG.Index.sporadic .co1).Model))
  exact ⟨2, Co1OriginalNormalizerTwo.original⟩

end SymmetricSubgroupAsymptotics.SporadicHypotheses
