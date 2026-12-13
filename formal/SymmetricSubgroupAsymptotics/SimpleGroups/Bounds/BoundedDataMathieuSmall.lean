import SymmetricSubgroupAsymptotics.Primitive.PrimitiveNonaffineBudget
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGMathieuElevenActualClassCount
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGMathieuElevenOuterBound
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGMathieuElevenActualEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGMathieuTwelveActualClassCount
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGMathieuTwelveOuterBound
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGMathieuTwelveActualEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGTypeARankTwoCardTwo

/-! The class-number data of `M₁₁` and `M₁₂`: every proper index is at least 11. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedDataMathieuSmall
open StrongClassBoundPrimitiveReduction PrimitiveNonaffineBudget CFSGReduction

theorem budget_eleven : Budget 11 75 := by
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

theorem m11 [Finite CFSG.Models.Presentations.M11.Model] [IsSimpleGroup CFSG.Models.Presentations.M11.Model] :
    BoundedData CFSG.Models.Presentations.M11.Model := by
  have hcard := CFSGMathieuElevenActualEquivalence.card
  refine ⟨11, 75, by decide, fun K hK => ?_, ?_, budget_eleven, by rw [hcard]; decide⟩
  · exact CFSGTypeARankTwoCardTwo.prime_le_proper_index 11 (by decide) (by rw [hcard]; decide) K hK
  · exact (Nat.mul_le_mul CFSGMathieuElevenActualClassCount.class_card_le_ten
      CFSGMathieuElevenOuterBound.outer_card_le_one).trans (by decide)

theorem m12 [Finite CFSG.Models.Presentations.M12.Model] [IsSimpleGroup CFSG.Models.Presentations.M12.Model] :
    BoundedData CFSG.Models.Presentations.M12.Model := by
  have hcard := CFSGMathieuTwelveActualEquivalence.card
  refine ⟨11, 75, by decide, fun K hK => ?_, ?_, budget_eleven, by rw [hcard]; decide⟩
  · exact CFSGTypeARankTwoCardTwo.prime_le_proper_index 11 (by decide) (by rw [hcard]; decide) K hK
  · exact Nat.mul_le_mul CFSGMathieuTwelveActualClassCount.class_card_le_fifteen
      CFSGMathieuTwelveOuterBound.outer_card_le_five

end SymmetricSubgroupAsymptotics.BoundedDataMathieuSmall
