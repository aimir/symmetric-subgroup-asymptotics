import SymmetricSubgroupAsymptotics.Assembly.AxiomCFSGCoarseTracey
import SymmetricSubgroupAsymptotics.Assembly.NativeExtendedCatalogueT1Internal

/-! T1 and all three targets with no independent coarse Tracey premise.
CFSG remains explicit as exactly TauCeti.ClassificationStatement, the statement
proved by the pinned AxiomMath/CFSG repository. The four remaining mathematical
inputs retain their existing types and scopes. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional
open CFSGReduction

variable (hCFSG : TauCeti.ClassificationStatement.{0})
    (lit : PreE7CharacterPublishedInputs)
    (hExceptionalOrbits : TraceyCorollaryThreeTwelveRawInput)
    (remainingNormalizerPairs : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingGoodSylowIndexAfterJankoTwoDihedral i →
        ∃ p, SolubleSylowNormalizerGeneration.SolubleSylowNormalizerPrime i.Model p)
    (remainingSimpleIndex : NativeExtendedCatalogueLMMNumericalCallback)

include hCFSG lit hExceptionalOrbits remainingNormalizerPairs remainingSimpleIndex in
theorem T1_of_cfsg_and_four_inputs : T1 :=
  NativeExtendedCatalogueT1Internal.of_internal_catalogue (classification hCFSG)
    lit hExceptionalOrbits remainingNormalizerPairs remainingSimpleIndex

include hCFSG lit hExceptionalOrbits remainingNormalizerPairs remainingSimpleIndex in
theorem allTargets_of_cfsg_and_four_inputs : AllTargets :=
  allTargets_iff_T1.mpr
    (T1_of_cfsg_and_four_inputs hCFSG lit hExceptionalOrbits
      remainingNormalizerPairs remainingSimpleIndex)

end SymmetricSubgroupAsymptotics.AxiomCFSGConditional
