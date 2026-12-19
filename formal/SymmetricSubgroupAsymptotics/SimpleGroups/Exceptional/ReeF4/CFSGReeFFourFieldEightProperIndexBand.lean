import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeF4.CFSGReeFFourFieldEightPrimeIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeF4.CFSGReeFFourWeightedFixedOrderUpper
import Mathlib.GroupTheory.GroupAction.Jordan
import SymmetricSubgroupAsymptotics.SimpleGroups.SmallIndexPrimitiveCosetAction
import SymmetricSubgroupAsymptotics.GroupTheory.SimpleLeastIndexCompositionChart

/-! The selected actual period109 survives the original central quotient.
For each actual proper K of index below218, the existing109 index floor
makes K maximal. Its SAME faithful primitive coset action therefore pays
the prime-cycle tuple bound. We infer no whole-group order formula and
no prime11 exclusion. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReeFFourFieldEightProperIndexBand
open CFSGReeFFourFieldParameters CFSGReeFFourFixedModelEquivalence
open CFSGReeFFourFixedAmbientHom CFSGReeFFourPerfectProjection
open CFSGReeFFourFixedBorelCardinality CFSGReeFFourFieldEightPrimePeriod
open CFSGReeFFourFieldEightFixedSelectedWord CFSGReeFFourFieldEightSelectedAction
open CFSGReeFFourFieldEightPrimeIndex

private instance fixedFinite : Finite (originalModelFixed 1) :=
  Finite.of_injective (fixedAmbientHom 1) (fixedAmbientHom_injective 1)
private instance originalFinite : Finite (CFSG.Models.ReeF4 1) :=
  Finite.of_surjective (fixedToOriginal 1 (by omega))
    (fixedToOriginal_surjective 1 (by omega))

/-- The selected period is used only through its already checked
return/nonreturn theorems and the actual prime-to109 quotient kernel. -/
theorem prime_oneOhNine_dvd_original_card :
    109 ∣ Nat.card (CFSG.Models.ReeF4 1) := by
  letI : MulAction (originalModelFixed 1) (Fin 26 → Field 1) :=
    MulAction.ofEndHom fixedVectorAction
  have hB : ¬109 ∣ Nat.card (fixedBorel 1) := by
    rw [fixedBorel_card]
    norm_num
  have hG : 109 ∣ Nat.card (originalModelFixed 1) := by
    apply PrimePeriodSimpleQuotientIndex.prime_dvd_card_of_point_period
      109 (by decide +kernel) selectedElement selectedVector
    · change fixedLinearAction (selectedElement^109) selectedVector = selectedVector
      exact selectedElement_period
    · change fixedLinearAction selectedElement selectedVector ≠ selectedVector
      exact selectedElement_moved
  exact PrimePeriodSimpleQuotientIndex.prime_dvd_card_quotient_of_kernel_le
    109 (by decide +kernel) (fixedToOriginal 1 (by omega))
    (fixedToOriginal_surjective 1 (by omega)) (fixedBorel 1)
    quotient_kernel_le_borel hB hG

end SymmetricSubgroupAsymptotics.CFSGReeFFourFieldEightProperIndexBand
