import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co3OriginalNormalizerTwo

/-! The normalizer-pair hypothesis for Co3, at the prime 2 (`Co3OriginalNormalizerTwo`). -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses

theorem normalizerPair_co3 : NormalizerPair .co3 := by
  intro _ _ _
  letI : Finite CFSG.Models.MatrixGroups.Co3.Model :=
    inferInstanceAs (Finite ((CFSG.Index.sporadic .co3).Model))
  exact ⟨2, Co3OriginalNormalizerTwo.original⟩

end SymmetricSubgroupAsymptotics.SporadicHypotheses
