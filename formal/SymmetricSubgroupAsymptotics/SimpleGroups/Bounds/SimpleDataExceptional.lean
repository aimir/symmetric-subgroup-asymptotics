import SymmetricSubgroupAsymptotics.Primitive.PrimitiveNonaffineBudget
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.LargeIndexPowerThreeEnvelopeNumerics
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.CFSGExceptionalOriginalComponentUpper
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.CFSGExceptionalHeisenbergIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.CFSGExceptionalIndexSquare
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.CFSGExceptionalLongChainStarIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.TwistedE6.CFSGTwistedE6HeisenbergIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.TwistedE6.CFSGTwistedE6OriginalOrderUpper
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.TwistedE6.CFSGTwistedE6GeckOriginalIndexSquare
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.HeisenbergScaledClassEnvelopeNumerics
import SymmetricSubgroupAsymptotics.SimpleGroups.NonabelianSimpleClassOrderHalf
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.F4.CFSGFFourE6HeisenbergIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.F4.CFSGFFourOriginalOrderUpper
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.F4.CFSGFFourBinaryQuadraticLeviIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.F4.CFSGFFourE6OriginalIndexSquare
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.Triality.CFSGTrialityGeckMiddlePairingIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.Triality.CFSGTrialityGeckProperIndexOrderBudget
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.Triality.CFSGTrialityBinaryRegularModuleIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.Triality.CFSGTrialityGeckOriginalIndexSquare
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.G2.CFSGGTwoScaledClassPacket
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.G2.CFSGGTwoPuncturedScalarClassPacket
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.G2.CFSGGTwoOriginalIndexSquare

/-! The class-number data of `E₆`, `E₇`, `E₈`, `²E₆`, `F₄`, `³D₄` and `G₂`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SimpleDataExceptional
open PrimitiveNonaffineBudget PrimitiveSocleRawStructure CFSGReduction

theorem class_card_le (S : Type) [Group S] [Finite S] : Nat.card (ConjClasses S) ≤ Nat.card S :=
  Nat.card_le_card_of_surjective ConjClasses.mk ConjClasses.mk_surjective

/-- A group whose proper subgroups have index at least 2048 and whose order is polynomial in the index. -/
theorem of_large_index {S : Type} [Group S] [Finite S] (q a d : ℕ) (hq : 0 < q) (had : a ≤ d * 66)
    (horder : Nat.card S * Nat.card (Outer S) ≤ q ^ a)
    (hindex : ∀ K : Subgroup S, K ≠ ⊤ → 2048 ≤ K.index)
    (hpow : ∀ K : Subgroup S, K ≠ ⊤ → q ^ d ≤ K.index)
    (hsquare : ∀ ell : ℕ, LeastProperIndex S ell → ell ^ 2 < Nat.card S) : SimpleData S := by
  refine simpleData_of_packet (fun K hK => ?_) hsquare
  have h1 : Nat.card (ConjClasses S) * Nat.card (Outer S) ≤ K.index ^ 66 :=
    (Nat.mul_le_mul_right _ (class_card_le S)).trans (horder.trans
      ((Nat.pow_le_pow_right hq had).trans ((pow_mul q d 66) ▸ Nat.pow_le_pow_left (hpow K hK) 66)))
  calc 25 * (Nat.card (ConjClasses S) * Nat.card (Outer S)) ^ 3 ≤ 25 * (K.index ^ 66) ^ 3 :=
        Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left h1 3)
    _ = 25 * K.index ^ 198 := by rw [← pow_mul]
    _ ≤ 3 ^ K.index := LargeIndexPowerThreeEnvelopeNumerics.scaled_power_le_three_power _ (hindex K hK)

theorem typeE6 (q : CFSG.PrimePower) [IsSimpleGroup (CFSG.Models.E6 q)] [Finite (CFSG.Models.E6 q)]
    (hn : ¬IsMulCommutative (CFSG.Models.E6 q)) : SimpleData (CFSG.Models.E6 q) :=
  of_large_index q.order 129 5 (Nat.pow_pos q.prime_isPrime.pos) (by decide)
    (CFSGExceptionalOriginalComponentUpper.E6_order_mul_outer_le q hn) (typeE6_2048_le_index q)
    (typeE6_field_fifth_le_index q) (CFSGExceptionalIndexSquare.typeE6_leastIndex_square_lt q)

theorem typeE7 (q : CFSG.PrimePower) [IsSimpleGroup (CFSG.Models.E7 q)] [Finite (CFSG.Models.E7 q)]
    (hn : ¬IsMulCommutative (CFSG.Models.E7 q)) : SimpleData (CFSG.Models.E7 q) :=
  of_large_index q.order 192 6 (Nat.pow_pos q.prime_isPrime.pos) (by decide)
    (CFSGExceptionalOriginalComponentUpper.E7_order_mul_outer_le q hn) (typeE7_2048_le_index q)
    (typeE7_field_sixth_le_index q) (CFSGExceptionalIndexSquare.typeE7_leastIndex_square_lt q)

theorem typeE8 (q : CFSG.PrimePower) [IsSimpleGroup (CFSG.Models.E8 q)] [Finite (CFSG.Models.E8 q)]
    (hn : ¬IsMulCommutative (CFSG.Models.E8 q)) : SimpleData (CFSG.Models.E8 q) :=
  of_large_index q.order 323 7 (Nat.pow_pos q.prime_isPrime.pos) (by decide)
    (CFSGExceptionalOriginalComponentUpper.E8_order_mul_outer_le q hn) (typeE8_2048_le_index q)
    (typeE8_field_seventh_le_index q) (CFSGExceptionalIndexSquare.typeE8_leastIndex_square_lt q)

theorem typeTwistedE6 (q : CFSG.PrimePower) [IsSimpleGroup (CFSG.Models.TwistedE6 q)]
    [Finite (CFSG.Models.TwistedE6 q)] (hn : ¬IsMulCommutative (CFSG.Models.TwistedE6 q)) :
    SimpleData (CFSG.Models.TwistedE6 q) :=
  of_large_index q.order 122 10 (Nat.pow_pos q.prime_isPrime.pos) (by decide)
    (CFSGTwistedE6OriginalOrderUpper.original_order_mul_outer_le q hn)
    (CFSGTwistedE6HeisenbergIndex.proper_index_ge_2048 q)
    (fun K hK => (Nat.le_mul_of_pos_left _ q.prime_isPrime.pos).trans
      (CFSGTwistedE6HeisenbergIndex.prime_mul_order_ten_le_proper_index q K hK))
    (CFSGTwistedE6GeckOriginalIndexSquare.original_index_square q)

theorem three_le_prime_of_order_eq_three (q : CFSG.PrimePower) (hq : q.order = 3) : 3 ≤ q.prime := by
  have hp : q.prime = 3 :=
    (Nat.Prime.pow_inj' q.prime_isPrime Nat.prime_three q.exponent_pos.ne' (by decide : (1 : ℕ) ≠ 0)
      (show q.prime ^ q.exponent = 3 ^ 1 by simpa only [pow_one] using! hq)).1
  omega

theorem typeF4 (q : CFSG.PrimePower) [IsSimpleGroup (CFSG.Models.F4 q)] [Finite (CFSG.Models.F4 q)]
    (hn : ¬IsMulCommutative (CFSG.Models.F4 q)) : SimpleData (CFSG.Models.F4 q) := by
  refine simpleData_of_packet (fun K hK => ?_)
    (CFSGFFourE6OriginalIndexSquare.original_index_square q.Field q.prime)
  have hcomponent := (Nat.mul_le_mul_right (Nat.card (Outer (CFSG.Models.F4 q)))
    (class_card_le (CFSG.Models.F4 q))).trans
    (CFSGFFourOriginalOrderUpper.typeFFour_order_mul_outer_le q hn)
  have hcube := Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left hcomponent 3)
  by_cases hq : 3 ≤ q.order
  · exact (hcube.trans
      (HeisenbergScaledClassEnvelopeNumerics.scaled_order_cube q.order q.prime hq
        q.prime_isPrime.two_le (three_le_prime_of_order_eq_three q))).trans
      (Nat.pow_le_pow_right (by decide)
        (CFSGFFourE6HeisenbergIndex.typeFFour_heisenberg_le_proper_index q K hK))
  · have htwo : 2 ≤ q.order := q.prime_isPrime.two_le.trans (Nat.le_self_pow q.exponent_pos.ne' q.prime)
    have hq2 : q.order = 2 := by omega
    rw [hq2] at hcube
    exact (hcube.trans (by decide +kernel : 25 * ((2 : ℕ) ^ 66) ^ 3 ≤ 3 ^ 128)).trans
      (Nat.pow_le_pow_right (by decide)
        (CFSGFFourBinaryQuadraticLeviIndex.typeFFour_binary_levi_le_proper_index q hq2 K hK))

theorem typeTriality (q : CFSG.PrimePower) [IsSimpleGroup (CFSG.Models.TrialityD4 q)]
    [Finite (CFSG.Models.TrialityD4 q)] (hn : ¬IsMulCommutative (CFSG.Models.TrialityD4 q)) :
    SimpleData (CFSG.Models.TrialityD4 q) := by
  refine simpleData_of_packet (fun K hK => ?_) (CFSGTrialityGeckOriginalIndexSquare.original_index_square q)
  have hclass := class_card_le (CFSG.Models.TrialityD4 q)
  by_cases hq : 3 ≤ q.order
  · have hcomponent : Nat.card (CFSG.Models.TrialityD4 q) *
        Nat.card (Outer (CFSG.Models.TrialityD4 q)) ≤ q.order ^ 35 :=
      (Nat.mul_le_mul (CFSGTrialityGeckOriginalOrderUpper.original_order_le_power q hn)
        (CFSGTrialityGeckProperIndexOrderBudget.original_outer_card_le_power q)).trans_eq (by ring)
    have hclass66 := ((Nat.mul_le_mul_right _ hclass).trans hcomponent).trans
      (Nat.pow_le_pow_right (by omega : 0 < q.order) (by decide : 35 ≤ 66))
    exact ((Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left hclass66 3)).trans
      (HeisenbergScaledClassEnvelopeNumerics.scaled_order_cube q.order q.prime hq
        q.prime_isPrime.two_le (three_le_prime_of_order_eq_three q))).trans
      (Nat.pow_le_pow_right (by decide)
        (CFSGTrialityGeckMiddlePairingIndex.typeTriality_middle_le_proper_index q K hK))
  · have htwo : 2 ≤ q.order := q.prime_isPrime.two_le.trans (Nat.le_self_pow q.exponent_pos.ne' q.prime)
    have hq2 : q.order = 2 := by omega
    have he : q.exponent = 1 :=
      (Nat.Prime.pow_inj' q.prime_isPrime Nat.prime_two q.exponent_pos.ne' (by decide : (1 : ℕ) ≠ 0)
        (show q.prime ^ q.exponent = 2 ^ 1 by simpa only [pow_one] using! hq2)).2
    have horder : Nat.card (CFSG.Models.TrialityD4 q) ≤ 12 * 2 ^ 28 := by
      simpa only [hq2] using!
        CFSGTrialityGeckOriginalOrderUpper.original_order_le_twelve_mul_power q hn
    have hhalf := NonabelianSimpleClassOrderHalf.twice_class_card_le_order hn
    have hclass2 : Nat.card (ConjClasses (CFSG.Models.TrialityD4 q)) ≤ 6 * 2 ^ 28 := by omega
    have hout : Nat.card (Outer (CFSG.Models.TrialityD4 q)) ≤ 3 := by
      simpa only [he, mul_one] using!
        CFSGTrialityGeckOriginalOuterBound.original_outer_card_le_three_exponent q
    have hcomponent := (Nat.mul_le_mul hclass2 hout).trans_eq (by ring : (6 * 2 ^ 28) * 3 = 18 * 2 ^ 28)
    exact ((Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left hcomponent 3)).trans
      (by decide +kernel : 25 * (18 * (2 : ℕ) ^ 28) ^ 3 ≤ 3 ^ 64)).trans
      (Nat.pow_le_pow_right (by decide)
        (CFSGTrialityBinaryRegularModuleIndex.typeTriality_binary_regular_le_proper_index q hq2 K hK))

theorem typeG2 (q : CFSG.PrimePower) (hs : q.order ≠ 2) [IsSimpleGroup (CFSG.Models.G2 q)]
    [Finite (CFSG.Models.G2 q)] (hn : ¬IsMulCommutative (CFSG.Models.G2 q)) :
    SimpleData (CFSG.Models.G2 q) := by
  refine simpleData_of_packet (fun K hK => ?_) (CFSGGTwoOriginalIndexSquare.typeGTwo_index_square q hs)
  by_cases hfour : q.order = 4
  · exact CFSGGTwoPuncturedScalarClassPacket.field_four_scaled_class_cube_le_proper_index q hfour hn K hK
  · exact CFSGGTwoScaledClassPacket.scaled_class_cube_le_proper_index_except_four q hs hfour hn K hK

end SymmetricSubgroupAsymptotics.SimpleDataExceptional
