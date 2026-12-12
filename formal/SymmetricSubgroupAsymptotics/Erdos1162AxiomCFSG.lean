import SymmetricSubgroupAsymptotics.AxiomCFSGTargets
import SymmetricSubgroupAsymptotics.Erdos1162

/-!
# Erdős Problem 1162 from CFSG and four published inputs

The statement `erdos_1162` of google-deepmind/formal-conjectures, commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with the answer `M_n`
(`Erdos1162.erdos_1162.answer`), follows from T1 by `Erdos1162.erdos_1162_of_T1`.
T1 follows from `TauCeti.ClassificationStatement`, the statement proved by the
pinned AxiomMath/CFSG repository, and the four remaining inputs of
`T1_of_cfsg_and_four_inputs`.
-/

set_option autoImplicit false

noncomputable section

namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional

open CFSGReduction Filter Asymptotics

/-- The statement `erdos_1162` of formal-conjectures, with the answer `M_n`, from CFSG
and the four remaining inputs of `T1_of_cfsg_and_four_inputs`. -/
theorem erdos_1162_of_cfsg_and_four_inputs
    (hCFSG : TauCeti.ClassificationStatement.{0})
    (lit : PreE7CharacterPublishedInputs)
    (hExceptionalOrbits : TraceyCorollaryThreeTwelveRawInput)
    (remainingNormalizerPairs : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingGoodSylowIndexAfterJankoTwoDihedral i →
        ∃ p, SolubleSylowNormalizerGeneration.SolubleSylowNormalizerPrime i.Model p)
    (remainingSimpleIndex : NativeExtendedCatalogueLMMNumericalCallback) :
    (fun n : ℕ ↦ (Erdos1162.f n : ℝ)) ~[atTop] Erdos1162.erdos_1162.answer :=
  Erdos1162.erdos_1162_of_T1
    (T1_of_cfsg_and_four_inputs hCFSG lit hExceptionalOrbits remainingNormalizerPairs
      remainingSimpleIndex)

end SymmetricSubgroupAsymptotics.AxiomCFSGConditional
