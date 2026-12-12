import SymmetricSubgroupAsymptotics.Erdos1162AxiomCFSG
import SymmetricSubgroupAsymptotics.SporadicHypothesisLists

/-! The Erdős 1162 corollary with its two sporadic-group hypotheses written as explicit lists.

This restates `erdos_1162_of_cfsg_and_four_inputs`. The normalizer-pair hypothesis now names its
twelve sporadic groups, and the least-index hypothesis names its twenty-one. Later corollaries
shorten these lists by proving the hypotheses for individual groups. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional
open CFSGReduction Filter Asymptotics SporadicHypotheses

theorem erdos_1162_of_cfsg_and_sporadic_lists
    (hCFSG : TauCeti.ClassificationStatement.{0})
    (lit : PreE7CharacterPublishedInputs)
    (hExceptionalOrbits : TraceyCorollaryThreeTwelveRawInput)
    (hNormalizer : ∀ s ∈ [CFSG.Sporadic.co1, .co2, .co3, .he, .hn, .hs, .j3, .j4, .ly, .mcl,
      .th, .monster], NormalizerPair s)
    (hIndex : ∀ s ∈ [CFSG.Sporadic.j1, .j2, .j3, .j4, .co1, .co2, .co3, .fi22, .fi23,
      .fi24Prime, .hs, .mcl, .he, .ru, .suz, .onan, .hn, .ly, .th, .babyMonster, .monster],
      IndexBounds s) :
    (fun n : ℕ ↦ (Erdos1162.f n : ℝ)) ~[atTop] Erdos1162.erdos_1162.answer :=
  erdos_1162_of_cfsg_and_four_inputs hCFSG lit hExceptionalOrbits
    (normalizer_callback_of_twelve hNormalizer) (simpleIndex_callback_of_twentyOne hIndex)

end SymmetricSubgroupAsymptotics.AxiomCFSGConditional
