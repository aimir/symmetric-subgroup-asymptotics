import SymmetricSubgroupAsymptotics.Erdos1162AxiomCFSGLists
import SymmetricSubgroupAsymptotics.CFSGPublishedTargetsExceptional

/-! The Erdős 1162 corollary in list form (`Erdos1162AxiomCFSGLists`) with Tracey's Corollary 3.12
replaced by the head bound that is deduced from it, `TraceyBinaryExceptionalThreeInput`. The proofs of
`NativeExtendedCatalogueT1Internal.of_internal_catalogue`, `T1_of_cfsg_and_four_inputs`,
`erdos_1162_of_cfsg_and_four_inputs` and `erdos_1162_of_cfsg_and_sporadic_lists` are repeated with
the new hypothesis. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueT1Internal
open CFSGReduction Non2UnipotentPrefixFiniteMenu

theorem of_internal_catalogue_exceptional
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification)
    (lit : PreE7CharacterPublishedInputs)
    (hExceptional : TraceyBinaryExceptionalThreeInput)
    (remainingNormalizerPairs : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingGoodSylowIndexAfterJankoTwoDihedral i →
        ∃ p, SolubleSylowNormalizerGeneration.SolubleSylowNormalizerPrime i.Model p)
    (remainingSimpleIndex : NativeExtendedCatalogueLMMNumericalCallback) : T1 := by
  exact T1_of_published_inputs_exceptional lit
    (NativeExtendedCatalogueSolubleGeneration.aschbacherGuralnick
      hclass remainingNormalizerPairs)
    hExceptional
    (NativeExtendedCatalogueLMM.transitiveCountInput_proved remainingSimpleIndex hclass)
    (NativeExtendedCataloguePermutationGeneratorInputs.coarse remainingSimpleIndex hclass)
    (NativeExtendedCataloguePermutationGeneratorInputs.mcIverNeumann remainingSimpleIndex hclass)
    (NativeExtendedCatalogueSufficientSimpleIndex.sufficientSimpleIndexBounds
      remainingSimpleIndex hclass)

end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueT1Internal

namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional
open CFSGReduction Filter Asymptotics SporadicHypotheses

theorem erdos_1162_of_cfsg_exceptional_and_sporadic_lists
    (hCFSG : TauCeti.ClassificationStatement.{0})
    (lit : PreE7CharacterPublishedInputs)
    (hExceptional : TraceyBinaryExceptionalThreeInput)
    (hNormalizer : ∀ s ∈ [CFSG.Sporadic.co1, .co2, .co3, .he, .hn, .hs, .j3, .j4, .ly, .mcl,
      .th, .monster], NormalizerPair s)
    (hIndex : ∀ s ∈ [CFSG.Sporadic.j1, .j2, .j3, .j4, .co1, .co2, .co3, .fi22, .fi23,
      .fi24Prime, .hs, .mcl, .he, .ru, .suz, .onan, .hn, .ly, .th, .babyMonster, .monster],
      IndexBounds s) :
    (fun n : ℕ ↦ (Erdos1162.f n : ℝ)) ~[atTop] Erdos1162.erdos_1162.answer :=
  Erdos1162.erdos_1162_of_T1
    (NativeExtendedCatalogueT1Internal.of_internal_catalogue_exceptional (classification hCFSG) lit
      hExceptional (normalizer_callback_of_twelve hNormalizer)
      (simpleIndex_callback_of_twentyOne hIndex))

end SymmetricSubgroupAsymptotics.AxiomCFSGConditional
