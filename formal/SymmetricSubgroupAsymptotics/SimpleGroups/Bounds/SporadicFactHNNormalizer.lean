import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNOriginalNormalizerTwo

/-! The normalizer-pair hypothesis for HN, at the prime 2 (`HNOriginalNormalizerTwo`). -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses

theorem normalizerPair_hn : NormalizerPair .hn := by
  intro _ _ _
  letI : Finite CFSG.Models.MatrixGroups.HN.Model :=
    inferInstanceAs (Finite ((CFSG.Index.sporadic .hn).Model))
  exact ⟨2, HNOriginalNormalizerTwo.original⟩

end SymmetricSubgroupAsymptotics.SporadicHypotheses
