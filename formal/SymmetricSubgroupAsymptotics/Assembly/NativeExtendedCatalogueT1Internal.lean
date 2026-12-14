import SymmetricSubgroupAsymptotics.Assembly.NativeExtendedCatalogueLMM
import SymmetricSubgroupAsymptotics.Assembly.NativeExtendedCataloguePermutationGeneratorInputs
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeExtendedCatalogueSufficientSimpleIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeExtendedCatalogueSolubleGeneration
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGSolubleSylowNormalizerT1Reduction

/-! Internal direct-classifier composition. The public conditional adapter
constructs this internal catalogue from the literal AxiomMath/TauCeti
classification statement. This file itself does not prove CFSG.
The remaining mathematical inputs are exactly GM, exceptional-orbit geometry,
and the unchanged normalizer12/numerical21 callbacks. Every old-classification
use is supplied by an actual-model theorem; no Tracey, bounded-sharp, MN, AG,
rank, or LMM conclusion is supplied as a separate input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueT1Internal
open CFSGReduction Non2UnipotentPrefixFiniteMenu

variable (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification)
    (lit : PreE7CharacterPublishedInputs)
    (hExceptionalOrbits : TraceyCorollaryThreeTwelveRawInput)
    (remainingNormalizerPairs : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingGoodSylowIndexAfterJankoTwoDihedral i →
        ∃ p, SolubleSylowNormalizerGeneration.SolubleSylowNormalizerPrime i.Model p)
    (remainingSimpleIndex : NativeExtendedCatalogueLMMNumericalCallback)

include hclass lit hExceptionalOrbits remainingNormalizerPairs remainingSimpleIndex in
theorem of_internal_catalogue : T1 := by
  exact T1_of_six_published_inputs_and_sufficientSimpleIndex lit
    (NativeExtendedCatalogueSolubleGeneration.aschbacherGuralnick
      hclass remainingNormalizerPairs)
    hExceptionalOrbits
    (NativeExtendedCatalogueLMM.transitiveCountInput_proved remainingSimpleIndex hclass)
    (NativeExtendedCataloguePermutationGeneratorInputs.coarse remainingSimpleIndex hclass)
    (NativeExtendedCataloguePermutationGeneratorInputs.mcIverNeumann remainingSimpleIndex hclass)
    (NativeExtendedCatalogueSufficientSimpleIndex.sufficientSimpleIndexBounds
      remainingSimpleIndex hclass)

include hclass lit hExceptionalOrbits remainingNormalizerPairs remainingSimpleIndex in
theorem allTargets_of_internal_catalogue : AllTargets :=
  allTargets_iff_T1.mpr
    (of_internal_catalogue hclass lit hExceptionalOrbits remainingNormalizerPairs remainingSimpleIndex)

end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueT1Internal
