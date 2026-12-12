import SymmetricSubgroupAsymptotics.Erdos1162AxiomCFSGLists
import SymmetricSubgroupAsymptotics.CoTwoOriginalNormalizerPrime

/-! Step 1: the normalizer-pair hypothesis holds for Co2, at the prime 23.

The proof is `CoTwoOriginalNormalizerPrime.prime_twentyThree`. The normalizer-pair list drops
from twelve groups to eleven; the least-index list is unchanged. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses

theorem normalizerPair_co2 : NormalizerPair .co2 := by
  intro _ _ _
  letI : IsSimpleGroup CFSG.Models.Presentations.Co2.Model :=
    inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .co2).Model))
  exact ⟨23, CoTwoOriginalNormalizerPrime.prime_twentyThree⟩

end SymmetricSubgroupAsymptotics.SporadicHypotheses

namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional
open CFSGReduction Filter Asymptotics SporadicHypotheses

theorem erdos_1162_of_cfsg_and_sporadic_lists_after_co2
    (hCFSG : TauCeti.ClassificationStatement.{0})
    (lit : PreE7CharacterPublishedInputs)
    (hExceptionalOrbits : TraceyCorollaryThreeTwelveRawInput)
    (hNormalizer : ∀ s ∈ [CFSG.Sporadic.co1, .co3, .he, .hn, .hs, .j3, .j4, .ly, .mcl,
      .th, .monster], NormalizerPair s)
    (hIndex : ∀ s ∈ [CFSG.Sporadic.j1, .j2, .j3, .j4, .co1, .co2, .co3, .fi22, .fi23,
      .fi24Prime, .hs, .mcl, .he, .ru, .suz, .onan, .hn, .ly, .th, .babyMonster, .monster],
      IndexBounds s) :
    (fun n : ℕ ↦ (Erdos1162.f n : ℝ)) ~[atTop] Erdos1162.erdos_1162.answer :=
  erdos_1162_of_cfsg_and_sporadic_lists hCFSG lit hExceptionalOrbits
    (forall_mem_of_split (A := [.co2]) (by decide)
      (forall_mem_cons_of normalizerPair_co2 (forall_mem_nil _)) hNormalizer)
    hIndex

end SymmetricSubgroupAsymptotics.AxiomCFSGConditional
