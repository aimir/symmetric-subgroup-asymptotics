import SymmetricSubgroupAsymptotics.Primitive.PrimitiveNonaffineBudget
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SimpleDataTypeARankOne
import SymmetricSubgroupAsymptotics.SimpleGroups.Alternating.AlternatingSmallPartitionCompositionCapacity
import SymmetricSubgroupAsymptotics.SimpleGroups.Alternating.AlternatingSixPartitionClassCapacity
import SymmetricSubgroupAsymptotics.SimpleGroups.Alternating.CFSGAlternatingMinimumIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Alternating.CFSGAlternatingOuterBound

/-! The class-number data of the alternating groups. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SimpleDataAlternating
open PrimitiveBudgetNumerics PrimitiveNonaffineBudget PrimitiveSocleRawStructure CFSGReduction

theorem twice_card (m : ℕ) (hm : 2 ≤ m) : 2 * Nat.card (alternatingGroup (Fin m)) = m.factorial := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  rw [Nat.card_eq_fintype_card, two_mul_card_alternatingGroup, Fintype.card_perm, Fintype.card_fin]

theorem large (m : ℕ) (hm : 7 ≤ m) : SimpleData (alternatingGroup (Fin m)) := by
  have hB : component (alternatingGroup (Fin m)) ≤ 2 * Nat.card (Nat.Partition m) := by
    have h1 := AlternatingConjugacyPartitionBound.class_card_le_partitions (I := Fin m)
      (by rw [Fintype.card_fin]; omega)
    rw [Fintype.card_fin] at h1
    have h2 := CFSGAlternatingOuterBound.outer_card_eq_two_of_ne_six m (by omega) (by omega)
    unfold component
    rw [mul_comm 2]
    exact Nat.mul_le_mul h1 h2.le
  have hindex := CFSGAlternatingMinimumIndex.degree_le_proper_index m (by omega)
  refine ⟨fun K hK => ?_, fun K hK => ?_,
    CFSGAlternatingMinimumIndex.leastProperIndex_square_lt_card m (by omega)⟩
  · exact (Nat.pow_le_pow_left hB 3).trans ((partition_cube_le hm).trans
      (Nat.pow_le_pow_right (by decide) (by have := hindex K hK; omega)))
  · by_cases h : K.index = m
    · right; rw [h, twice_card m (by omega)]
    · left
      exact budget_mono hB (nonnatural_budget hm (by have := hindex K hK; omega))

theorem alternating (m : ℕ) (hm : 5 ≤ m) [IsSimpleGroup (alternatingGroup (Fin m))]
    (hn : ¬IsMulCommutative (alternatingGroup (Fin m))) : SimpleData (alternatingGroup (Fin m)) := by
  by_cases h7 : 7 ≤ m
  · exact large m h7
  have : m = 5 ∨ m = 6 := by omega
  rcases this with rfl | rfl
  · have hcard := twice_card 5 (by decide)
    rw [show Nat.factorial 5 = 120 from rfl] at hcard
    exact SimpleDataTypeARankOne.simpleData_of_sixty hn (by omega)
      (Nat.mul_le_mul AlternatingSmallPartitionCompositionCapacity.alternating_five_class_card_le
        (CFSGAlternatingOuterBound.outer_card_eq_two_of_ne_six 5 (by decide) (by decide)).le)
      (CFSGAlternatingMinimumIndex.leastProperIndex_square_lt_card 5 (by decide))
  · have hcard := twice_card 6 (by decide)
    rw [show Nat.factorial 6 = 720 from rfl] at hcard
    exact SimpleDataTypeARankOne.simpleData_of_threeSixty (by omega)
      (Nat.mul_le_mul AlternatingSixPartitionClassCapacity.alternating_six_class_card_le
        (CFSGAlternatingOuterBound.outer_card_le_four 6 (by decide)))
      (CFSGAlternatingMinimumIndex.degree_le_proper_index 6 (by decide))
      (CFSGAlternatingMinimumIndex.leastProperIndex_square_lt_card 6 (by decide))

end SymmetricSubgroupAsymptotics.SimpleDataAlternating
