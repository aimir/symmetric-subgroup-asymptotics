import SymmetricSubgroupAsymptotics.Primitive.PrimitiveNonaffineBudget
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SmallReeScaledClassEnvelopeNumerics
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeG2.CFSGReeGTwoOriginalOrderBounds
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeG2.CFSGReeGTwoRectangularPermutationDegree
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeG2.CFSGReeGTwoOriginalIndexSquare
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.Suzuki.SuzukiScaledClassEnvelopeNumerics
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.Suzuki.CFSGSuzukiQuadraticTorusIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.Suzuki.CFSGSuzukiModelCardinality
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.Suzuki.CFSGSuzukiOuterBound
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.Suzuki.CFSGSuzukiLeastIndexOrder
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGConjugacyMinimumIndexBound
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeF4.ReeFFourScaledClassEnvelopeNumerics
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeF4.CFSGReeFFourPuncturedMiddleSuzukiIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeF4.CFSGReeFFourWeightedFixedOrderUpper
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeF4.CFSGReeFFourOriginalOuterBound
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeF4.CFSGReeFFourOriginalIndexSquare
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeF4.CFSGReeFFourFieldEightPrimeIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeF4.CFSGReeFFourFieldEightProperIndexBand
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeF4.CFSGReeFFourFieldEightSylowIndexObstruction
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeF4.CFSGReeFFourSixteenCellCardinality
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SimplePrimeProperIndexBandExclusion

/-! The class-number data of the Suzuki and Ree groups. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SimpleDataSuzukiRee
open PrimitiveNonaffineBudget PrimitiveSocleRawStructure CFSGReduction
open SuzukiQuadraticTorusClassNumerics

theorem class_card_le (S : Type) [Group S] [Finite S] : Nat.card (ConjClasses S) ≤ Nat.card S :=
  Nat.card_le_card_of_surjective ConjClasses.mk ConjClasses.mk_surjective

theorem reeG2 (m : ℕ) (hm : 1 ≤ m) [IsSimpleGroup (CFSG.Models.ReeG2 m)] [Finite (CFSG.Models.ReeG2 m)] :
    SimpleData (CFSG.Models.ReeG2 m) := by
  refine simpleData_of_packet (fun K hK => ?_) (CFSGReeGTwoOriginalIndexSquare.original_index_square m hm)
  have hindex := CFSGReeGTwoRectangularPermutationDegree.three_field_card_le_proper_index m hm K hK
  exact (Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left
    ((Nat.mul_le_mul_right _ (class_card_le _)).trans
      (CFSGReeGTwoOriginalOrderBounds.original_component_le_eighth m hm)) 3)).trans
    ((SmallReeScaledClassEnvelopeNumerics.scaled_component_cube (2 * m + 1) (by omega)).trans
      (Nat.pow_le_pow_right (by decide) hindex))

theorem reeF4_large (m : ℕ) (hm : 2 ≤ m) [IsSimpleGroup (CFSG.Models.ReeF4 m)]
    [Finite (CFSG.Models.ReeF4 m)] : SimpleData (CFSG.Models.ReeF4 m) := by
  refine simpleData_of_packet (fun K hK => ?_)
    (CFSGReeFFourOriginalIndexSquare.original_index_square m (by omega))
  have hindex := CFSGReeFFourPuncturedMiddleSuzukiIndex.middle_suzuki_le_proper_index m (by omega) K hK
  have horder : Nat.card (CFSG.Models.ReeF4 m) * Nat.card (Outer (CFSG.Models.ReeF4 m)) ≤
      ReeFFourOrderCubeTailNumerics.fieldOrder m ^ 26 * (2 * m + 1) :=
    Nat.mul_le_mul (CFSGReeFFourWeightedFixedOrderUpper.original_ree_order_le m)
      (CFSGReeFFourOriginalOuterBound.outer_card_le m (by omega))
  exact (Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left
    ((Nat.mul_le_mul_right _ (class_card_le _)).trans horder) 3)).trans
    ((ReeFFourScaledClassEnvelopeNumerics.scaled_component_cube_punctured m hm).trans
      (Nat.pow_le_pow_right (by decide) hindex))

theorem reeF4_eight_index [IsSimpleGroup (CFSG.Models.ReeF4 1)] [Finite (CFSG.Models.ReeF4 1)]
    (K : Subgroup (CFSG.Models.ReeF4 1)) (hK : K ≠ ⊤) : 218 ≤ K.index := by
  have hnext : ¬109 + 1 ∣ Nat.card (CFSG.Models.ReeF4 1) := fun hd =>
    CFSGReeFFourSixteenCellCardinality.eleven_not_dvd_original_fieldEight
      ((by decide : 11 ∣ 109 + 1).trans hd)
  rcases SimplePrimeProperIndexBandExclusion.index_eq_prime_or_two_mul_le 109 (by decide +kernel)
    (fun L hL => CFSGReeFFourFieldEightPrimeIndex.proper_index_le L hL)
    CFSGReeFFourFieldEightProperIndexBand.prime_oneOhNine_dvd_original_card hnext K hK with h | h
  · exact absurd h (CFSGReeFFourFieldEightSylowIndexObstruction.index_ne_oneOhNine K)
  · exact h

theorem reeF4 (m : ℕ) (hm : 1 ≤ m) [IsSimpleGroup (CFSG.Models.ReeF4 m)]
    [Finite (CFSG.Models.ReeF4 m)] : SimpleData (CFSG.Models.ReeF4 m) := by
  by_cases h2 : 2 ≤ m
  · exact reeF4_large m h2
  obtain rfl : m = 1 := by omega
  refine simpleData_of_packet (fun K hK => ?_)
    (CFSGReeFFourOriginalIndexSquare.original_index_square 1 (by omega))
  have horder : Nat.card (CFSG.Models.ReeF4 1) * Nat.card (Outer (CFSG.Models.ReeF4 1)) ≤ 8 ^ 26 * 3 :=
    Nat.mul_le_mul (CFSGReeFFourWeightedFixedOrderUpper.original_ree_order_le 1)
      (CFSGReeFFourOriginalOuterBound.outer_card_le 1 (by omega))
  exact (Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left
    ((Nat.mul_le_mul_right _ (class_card_le _)).trans horder) 3)).trans
    ((by decide +kernel : 25 * (8 ^ 26 * 3) ^ 3 ≤ 3 ^ 218).trans
      (Nat.pow_le_pow_right (by decide) (reeF4_eight_index K hK)))

theorem suzuki (m : ℕ) (hm : 1 ≤ m) [IsSimpleGroup (CFSG.Models.Suzuki m)] [Finite (CFSG.Models.Suzuki m)]
    (hn : ¬IsMulCommutative (CFSG.Models.Suzuki m)) : SimpleData (CFSG.Models.Suzuki m) := by
  have hN : Nat.card (CFSG.Models.Suzuki m) = orderBound (fieldOrder m) := by
    rw [CFSGSuzukiModelCardinality.model_card, CFSGSuzukiFieldParameters.field_card]
    rfl
  have hO := CFSGSuzukiOuterBound.outer_card_le m hm
  have hindex : ∀ K : Subgroup (CFSG.Models.Suzuki m), K ≠ ⊤ → indexBound m ≤ K.index := fun K hK =>
    CFSGSuzukiQuadraticTorusIndex.suzuki_quadratic_torus_le_proper_index m hm K hK
  refine simpleData_of_packet (fun K hK => ?_) (CFSGSuzukiLeastIndexOrder.leastProperIndex_square_lt_card m hm)
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) (hindex K hK))
  by_cases hone : m = 1
  · subst m
    have hz : Subgroup.center (CFSG.Models.Suzuki 1) = ⊥ := by
      rcases (inferInstance : (Subgroup.center (CFSG.Models.Suzuki 1)).Normal).eq_bot_or_eq_top with h | h
      · exact h
      · exact (hn (Subgroup.center_eq_top_iff.mp h)).elim
    have hclass := CFSGConjugacyMinimumIndexBound.class_card_le_div_add_one (indexBound 1) (by decide) hz hindex
    rw [hN] at hclass
    have hhead : orderBound (fieldOrder 1) / indexBound 1 + 1 = 1041 := by decide
    rw [hhead] at hclass
    exact (Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left (Nat.mul_le_mul hclass hO) 3)).trans
      (by decide +kernel)
  · have hh := Nat.mul_le_mul (class_card_le (CFSG.Models.Suzuki m)) hO
    rw [hN] at hh
    exact (Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left hh 3)).trans
      (SuzukiScaledClassEnvelopeNumerics.scaled_component_cube_tail m (by omega))

end SymmetricSubgroupAsymptotics.SimpleDataSuzukiRee
