import SymmetricSubgroupAsymptotics.Assembly.NativeExtendedCatalogueTraceyOrdinary
import SymmetricSubgroupAsymptotics.Assembly.ActualRawMonsterPrimitiveOrdinary
import SymmetricSubgroupAsymptotics.Assembly.OriginalRawMonsterOrdinaryStep
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeExtendedCatalogueSufficientSimpleIndex
import SymmetricSubgroupAsymptotics.Primitive.ImprimitiveMinimumRateScaling
import SymmetricSubgroupAsymptotics.GroupTheory.WeakTransitiveDegreeInduction

/-! A proved weak generator budget for the SAME actual transitive top.
It follows from the independent coarse extended-classifier theorem.
No LMM conclusion, family count, or numerical count recurrence is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics
open CFSGReduction

/-- This is the unchanged existing numerical21 callback, not a new input. -/
abbrev NativeExtendedCatalogueLMMNumericalCallback :=
  ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
    ¬IsMulCommutative i.Model → RemainingSufficientSimpleIndexAfterMathieuTwentyFourComplete i →
      ModelBoundsAfterMathieuTwentyFourIndexSquare i

namespace NativeExtendedCatalogueWeakGeneratorBudget

theorem exists_uniform_generator_budget (remaining : NativeExtendedCatalogueLMMNumericalCallback)
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ J : Subgroup (Equiv.Perm (Fin n)), MulAction.IsPretransitive J (Fin n) →
        (MarkedC4.genRank J : ℝ) ≤ C * WeakTransitiveDegreeInduction.rate n := by
  refine ⟨2,by norm_num,?_⟩
  intro n hn J ht
  obtain ⟨S,hS,hcard⟩ := NativeExtendedCatalogueTraceyOrdinary.traceyPermutationGeneratorInput
    (fun D _ e => ActualRawMonsterPrimitiveOrdinary.genRank_le_ceiling D e)
    (fun J _ _ block _ D _ e => OriginalRawMonsterOrdinaryStep.genRank_le_ceiling J block D e)
    (ExtendedCatalogueSufficientSimpleIndex.retained_callback remaining) hclass n J hn ht
  have hrank : MarkedC4.genRank J ≤ traceyPermutationGeneratorCeiling n :=
    (MarkedC4.genRank_le hS).trans hcard
  have hreal : (MarkedC4.genRank J : ℝ) ≤ traceyPermutationGeneratorCeiling n := by
    exact_mod_cast hrank
  have hmin : ActualWreathChiefUnitMinimumRate.rate n ≤ WeakTransitiveDegreeInduction.rate n :=
    min_le_right _ _
  exact hreal.trans ((ImprimitiveMinimumRateScaling.ceiling_le_twice_rate n hn).trans
    (mul_le_mul_of_nonneg_left hmin (by norm_num)))

end NativeExtendedCatalogueWeakGeneratorBudget
end SymmetricSubgroupAsymptotics
