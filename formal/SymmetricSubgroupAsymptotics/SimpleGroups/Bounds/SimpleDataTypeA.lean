import SymmetricSubgroupAsymptotics.Primitive.PrimitiveNonaffineBudget
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGTypeAScaledClassPacket
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGTypeACoefficientScaledClassPacket
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGTypeARankTwoCardThree
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGTypeARankTwoCardTwo
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGTypeARankTwoClassCube
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGTypeARankTwoQuaternaryClassPacket
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGTypeARankThreeBinaryClassPacket
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGTypeAOuterGcdCardinality
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGTypeALeastIndexSquare

/-! The class-number data of the projective special linear groups of rank at least two. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SimpleDataTypeA
open StrongClassBoundPrimitiveReduction PrimitiveNonaffineBudget PrimitiveSocleRawStructure CFSGReduction

theorem budgets : Budget 7 16 ∧ Budget 8 28 ∧ Budget 16 120 := by
  unfold Budget
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;>
    first
    | exact absurd h (by decide)
    | decide +kernel

theorem typeA (r : ℕ) (hr : 2 ≤ r) (q : CFSG.PrimePower)
    [IsSimpleGroup (CFSG.Models.A r q)] [Finite (CFSG.Models.A r q)] : SimpleData (CFSG.Models.A r q) := by
  have hsq := CFSGTypeALeastIndexSquare.typeA_leastProperIndex_square_lt_card r hr q
  have hq2 : 2 ≤ q.order := q.prime_isPrime.two_le.trans (Nat.le_self_pow q.exponent_pos.ne' q.prime)
  by_cases hwindow : 8 ≤ r ∨ (5 ≤ r ∧ 3 ≤ q.order) ∨ (4 ≤ r ∧ 4 ≤ q.order) ∨
      (r = 3 ∧ 5 ≤ q.order) ∨ (r = 2 ∧ 5 ≤ q.order)
  · exact simpleData_of_packet
      (CFSGTypeAScaledClassPacket.scaled_class_cube_le_proper_index r q hwindow) hsq
  by_cases hcoeff : (4 ≤ r ∧ q.order = 2) ∨ (r = 3 ∧ (q.order = 3 ∨ q.order = 4)) ∨ (r = 4 ∧ q.order = 3)
  · exact simpleData_of_packet
      (CFSGTypeACoefficientScaledClassPacket.scaled_class_cube_le_proper_index r q hcoeff) hsq
  have hrest : (r = 3 ∧ q.order = 2) ∨ (r = 2 ∧ (q.order = 2 ∨ q.order = 3 ∨ q.order = 4)) := by omega
  rcases hrest with ⟨rfl, hq⟩ | ⟨rfl, hq | hq | hq⟩
  · exact simpleData_of_bound 28 8
      (CFSGTypeARankThreeBinaryClassPacket.component_class_card_le_twentyEight q hq) (by decide)
      (CFSGTypeARankThreeBinaryClassPacket.proper_index_ge_eight q hq) budgets.2.1 hsq
  · have he : q.exponent = 1 :=
      (Nat.Prime.pow_inj' q.prime_isPrime Nat.prime_two q.exponent_pos.ne' (by decide : (1 : ℕ) ≠ 0)
        (show q.prime ^ q.exponent = 2 ^ 1 from hq)).2
    have hc : Nat.card (ConjClasses (CFSG.Models.A 2 q)) ≤ 8 := by
      have h := CFSGTypeARankTwoClassCube.class_card_le q
      rw [hq] at h
      exact h.trans (by decide)
    have ho : Nat.card (Outer (CFSG.Models.A 2 q)) ≤ 2 := by
      have h := CFSGTypeAOuterGcdCardinality.typeA_higher_outer_card_le_gcd 2 (by decide) q
      refine h.trans ?_
      rw [he, hq]
      decide
    exact simpleData_of_bound 16 7 (Nat.mul_le_mul hc ho) (by decide)
      (CFSGTypeARankTwoCardTwo.proper_index_ge_seven q hq) budgets.1 hsq
  · exact simpleData_of_packet (CFSGTypeARankTwoCardThree.scaled_class_cube_le_proper_index q hq) hsq
  · refine simpleData_of_bound 120 16
      (CFSGTypeARankTwoQuaternaryClassPacket.component_class_card_le_oneTwenty q hq) (by decide)
      (fun K hK => ?_) budgets.2.2 hsq
    simpa only [hq] using!
      CFSGTypeAProperIndexOrderBudget.typeA_higher_field_power_le_proper_index 2 (by decide) q K hK

end SymmetricSubgroupAsymptotics.SimpleDataTypeA
