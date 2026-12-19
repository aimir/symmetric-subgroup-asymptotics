import SymmetricSubgroupAsymptotics.Primitive.BoundedSharpTitsCompleteActualResidual
import SymmetricSubgroupAsymptotics.Primitive.EightPointMinimalFailureDegreeSixOrSeven
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveDegreeSixOrdinaryGeneratorsWithoutIndexInput
import SymmetricSubgroupAsymptotics.Primitive.SevenPointSimpleSylowNormalizerExact
import SymmetricSubgroupAsymptotics.SimpleGroups.CFSGInvolutionOrder
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGYSectionEvenOrder
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.MatrixModelSelectedPointPeriodTwo
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Suzuki.CFSGSuzPackedRows
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Monster.CFSGMonsterSelectedDerivedInvolution
import SymmetricSubgroupAsymptotics.Primitive.OneFactorSocleEightCosetOrdinaryGenerators
import SymmetricSubgroupAsymptotics.Primitive.ElementarySylowEightActualTopObstructionFalse

/-! Cumulative bounded sharp reduction after both eight-point closures.
The original primitive sporadic D, independent global ten-point failure,
and original nonaffine block D remain exactly those of the old wrapper.
No replacement estimate, callback or weaker tag guard is introduced. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedSharpEightClosedActualResidual
open TraceySharpHalfDegreeNumerics

variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))

def ActualResidual : Prop :=
  BoundedSharpTitsCompleteActualResidual.PrimitiveSporadicResidual J ∨
    Nonempty (OriginalAffineBoundedSharpCoTwoTopRefinement.CumulativeGlobalCounterexample 10) ∨
      BoundedSharpTitsCompleteActualResidual.OriginalNonaffineSporadicResidual J

theorem not_original_affine_top_residual :
    ¬BoundedSharpTitsCompleteActualResidual.OriginalAffineTopResidual J := by
  rintro ⟨h16,ht,hrest⟩
  letI : MulAction.IsPretransitive J (Fin n) := ht
  obtain ⟨x₀,block,hprofile,hbad⟩ := hrest
  exact ElementarySylowEightActualTopObstructionFalse.no_cumulative_actual_top_obstruction hbad

end SymmetricSubgroupAsymptotics.BoundedSharpEightClosedActualResidual
