import SymmetricSubgroupAsymptotics.Assembly.AxiomCFSGConditional
import SymmetricSubgroupAsymptotics.Assembly.NativeExtendedCataloguePermutationGeneratorInputs

/-! Coarse permutation generation, conditional on the literal classification
statement used by AxiomMath/CFSG and the unchanged numerical21 callback.
Neither a project catalogue nor a generator theorem is an input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional
open CFSGReduction

theorem coarseTracey
    (hCFSG : TauCeti.ClassificationStatement.{0})
    (remainingSimpleIndex : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model →
        RemainingSufficientSimpleIndexAfterMathieuTwentyFourComplete i →
        ModelBoundsAfterMathieuTwentyFourIndexSquare i) :
    TraceyPermutationGeneratorInput :=
  NativeExtendedCataloguePermutationGeneratorInputs.coarse
    remainingSimpleIndex (classification hCFSG)

end SymmetricSubgroupAsymptotics.AxiomCFSGConditional
