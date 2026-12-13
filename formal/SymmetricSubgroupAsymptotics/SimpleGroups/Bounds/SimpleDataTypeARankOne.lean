import SymmetricSubgroupAsymptotics.Primitive.PrimitiveNonaffineBudget
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGPSLTwoScaledClassPacket
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGPSLTwoImprovedScaledClassPacket
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGPSLTwoTwentyFiveScaledClassPacket
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGPSLTwoEvenSharpClassPacket
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGPSLTwoEvenOuterBound
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGPSLTwoEvenPermutationDegree
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGPSLTwoNineOrdinaryPacket
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGTypeARankOneCardNine
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGTypeARankOneOddClassCube
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGPSLTwoOuterBound
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGPSLTwoOddTorusCardinality
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGPSLTwoLeastIndexOrder
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGTypeARankTwoCardTwo
import SymmetricSubgroupAsymptotics.GroupTheory.NonabelianSimpleProperIndex

/-! The class-number data of `PSL₂(q)`, `q ≥ 4`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SimpleDataTypeARankOne
open StrongClassBoundPrimitiveReduction PrimitiveBudgetNumerics PrimitiveNonaffineBudget
  PrimitiveSocleRawStructure CFSGReduction

theorem budgets : Budget 7 12 ∧ Budget 8 27 ∧ Budget 6 10 ∧ Budget 8 28 := by
  unfold Budget
  refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> intro h <;>
    first
    | exact absurd h (by decide)
    | decide +kernel

/-- A group with the orders and class bounds of `A₅`. -/
theorem simpleData_of_sixty {S : Type} [Group S] [Finite S] [IsSimpleGroup S] (hn : ¬IsMulCommutative S)
    (hcard : Nat.card S = 60) (hB : component S ≤ 10)
    (hs : ∀ ell : ℕ, LeastProperIndex S ell → ell ^ 2 < Nat.card S) : SimpleData S where
  cube K hK := by
    have h5 := nonabelianSimple_proper_index_five_le (fun hc => hn (isMulCommutative_iff.mpr hc)) K hK
    exact (Nat.pow_le_pow_left hB 3).trans ((by decide : 10 ^ 3 ≤ 5 ^ 6).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  budget K hK := by
    have h5 := nonabelianSimple_proper_index_five_le (fun hc => hn (isMulCommutative_iff.mpr hc)) K hK
    by_cases h : K.index = 5
    · right; rw [h, hcard]; decide
    · left; exact budget_of_le (show 6 ≤ K.index by omega) (by decide) (budget_mono hB budgets.2.2.1)
  square := hs

/-- A group with the order and class bound of `A₆`. -/
theorem simpleData_of_threeSixty {S : Type} [Group S] [Finite S]
    (hcard : Nat.card S = 360) (hB : component S ≤ 28) (h6 : ∀ K : Subgroup S, K ≠ ⊤ → 6 ≤ K.index)
    (hs : ∀ ell : ℕ, LeastProperIndex S ell → ell ^ 2 < Nat.card S) : SimpleData S where
  cube K hK := (Nat.pow_le_pow_left hB 3).trans ((by decide : 28 ^ 3 ≤ 5 ^ 7).trans
      (Nat.pow_le_pow_right (by decide) (by have := h6 K hK; omega)))
  budget K hK := by
    have h7 : K.index ≠ 7 := by
      intro h
      have hd := K.index_dvd_card
      rw [h, hcard] at hd
      exact absurd hd (by decide)
    have := h6 K hK
    by_cases h : K.index = 6
    · right; rw [h, hcard]; decide
    · left; exact budget_of_le (show 8 ≤ K.index by omega) (by decide) (budget_mono hB budgets.2.2.2)
  square := hs

theorem odd_order (q : CFSG.PrimePower) (hp : q.prime ≠ 2) :
    2 * Nat.card (CFSG.Models.A 1 q) = (q.order - 1) * q.order * (q.order + 1) := by
  have hchar : ringChar q.Field ≠ 2 := by rw [ringChar.eq q.Field q.prime]; exact hp
  have h := CFSGPSLTwoOddTorusCardinality.twice_projective_card_eq (F := q.Field) hchar
  change 2 * Nat.card (CFSG.Models.A 1 q) =
    (Nat.card q.Field - 1) * Nat.card q.Field * (Nat.card q.Field + 1) at h
  rwa [q.card_field] at h

theorem parameters (q : CFSG.PrimePower) {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hq : q.order = p ^ a) :
    q.prime = p ∧ q.exponent = a :=
  Nat.Prime.pow_inj' q.prime_isPrime hp q.exponent_pos.ne' ha hq

theorem odd_prime_component (q : CFSG.PrimePower) {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hq : q.order = p) :
    component (CFSG.Models.A 1 q) ≤ (p + 5) / 2 * 2 := by
  obtain ⟨h1, h3⟩ := parameters q hp one_ne_zero (hq.trans (pow_one p).symm)
  have hc := CFSGTypeARankOneOddClassCube.twice_class_card_le q (by omega)
  have ho : Nat.card (Outer (CFSG.Models.A 1 q)) ≤ 2 :=
    (CFSGPSLTwoOuterBound.typeA_rank_one_outer_card q).trans (by omega)
  rw [hq] at hc
  exact Nat.mul_le_mul (by omega) ho

/-- Prime powers between 10 and 50. -/
theorem profile (q : CFSG.PrimePower) (h10 : 10 ≤ q.order) (h50 : q.order ≤ 50) (h25 : q.order ≠ 25) :
    CFSGPSLTwoImprovedScaledClassPacket.FieldProfile q := by
  have hpos := q.exponent_pos
  have hpp := q.prime_isPrime
  have hqe : q.order = q.prime ^ q.exponent := rfl
  unfold CFSGPSLTwoImprovedScaledClassPacket.FieldProfile
  by_cases he : q.exponent = 1
  · left
    rw [he, pow_one] at hqe
    refine ⟨hqe ▸ hpp, ?_⟩
    by_contra h
    have h11 : q.order = 10 := by omega
    rw [hqe] at h11
    rw [h11] at hpp
    exact absurd hpp (by decide)
  have hp7 : q.prime ≤ 7 := by
    by_contra h
    have h1 := (Nat.pow_le_pow_left (show 8 ≤ q.prime by omega) 2).trans
      (Nat.pow_le_pow_right hpp.pos (show 2 ≤ q.exponent by omega))
    omega
  have he5 : q.exponent ≤ 5 := by
    by_contra h
    have h1 := (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 6 ≤ q.exponent by omega)).trans
      (Nat.pow_le_pow_left hpp.two_le _)
    omega
  generalize q.order = n at *
  generalize q.prime = p at *
  generalize q.exponent = e at *
  have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
    have := hpp.two_le
    interval_cases p <;> first | decide | (exfalso; revert hpp; decide)
  rcases this with rfl | rfl | rfl | rfl <;> interval_cases e <;> norm_num at hqe <;> omega

theorem typeA_rank_one (q : CFSG.PrimePower) (hq4 : 4 ≤ q.order)
    [IsSimpleGroup (CFSG.Models.A 1 q)] [Finite (CFSG.Models.A 1 q)]
    (hn : ¬IsMulCommutative (CFSG.Models.A 1 q)) : SimpleData (CFSG.Models.A 1 q) := by
  have hsq : ∀ ell : ℕ, LeastProperIndex (CFSG.Models.A 1 q) ell → ell ^ 2 < Nat.card (CFSG.Models.A 1 q) :=
    CFSGPSLTwoGeometry.leastProperIndex_square_lt_card (F := q.Field) (by rw [q.card_field]; exact hq4)
  by_cases h51 : 51 ≤ q.order
  · exact simpleData_of_packet (CFSGPSLTwoScaledClassPacket.scaled_class_cube_le_proper_index q h51) hsq
  by_cases h25 : q.order = 25
  · exact simpleData_of_packet
      (CFSGPSLTwoTwentyFiveScaledClassPacket.scaled_class_cube_le_proper_index q h25) hsq
  by_cases h10 : 10 ≤ q.order
  · exact simpleData_of_packet
      (CFSGPSLTwoImprovedScaledClassPacket.scaled_class_cube_le_proper_index q
        (profile q h10 (by omega) h25)) hsq
  have h6 : q.order ≠ 6 := by
    intro h
    have hqe : q.prime ^ q.exponent = 6 := h
    have hd2 : q.prime = 2 := by
      have h1 : 2 ∣ q.prime ^ q.exponent := by rw [hqe]; decide
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two q.prime_isPrime).mp
        (Nat.prime_two.dvd_of_dvd_pow h1)).symm
    have hd3 : q.prime = 3 := by
      have h1 : 3 ∣ q.prime ^ q.exponent := by rw [hqe]; decide
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three q.prime_isPrime).mp
        (Nat.prime_three.dvd_of_dvd_pow h1)).symm
    omega
  have : q.order = 4 ∨ q.order = 5 ∨ q.order = 7 ∨ q.order = 8 ∨ q.order = 9 := by omega
  rcases this with hq | hq | hq | hq | hq
  · obtain ⟨hp, he⟩ := parameters q Nat.prime_two two_ne_zero (hq.trans (by decide : 4 = 2 ^ 2))
    have hc := CFSGPSLTwoEvenSharpClassPacket.typeA_rank_one_class_card_le q hp
    have ho : Nat.card (Outer (CFSG.Models.A 1 q)) ≤ 2 :=
      (CFSGPSLTwoEvenOuterBound.typeA_rank_one_outer_card q hp).trans he.le
    rw [hq] at hc
    have hcard : Nat.card (CFSG.Models.A 1 q) = 60 := by
      have hchar : ringChar q.Field = 2 := (ringChar.eq q.Field q.prime).trans hp
      change Nat.card (CFSGPSLTwoRootCoordinates.PSL (F := q.Field)) = 60
      rw [CFSGPSLTwoGeometry.projective_card_eq_torus_mul,
        CFSGPSLTwoEvenOuterBound.pairTorus_card_eq_units hchar,
        Nat.card_units, q.card_field, hq]
    exact simpleData_of_sixty hn hcard (Nat.mul_le_mul hc ho) hsq
  · have hcard := odd_order q (by
      rw [(parameters q Nat.prime_five one_ne_zero (hq.trans (pow_one 5).symm)).1]; decide)
    rw [hq] at hcard
    exact simpleData_of_sixty hn (by omega)
      ((odd_prime_component q Nat.prime_five (by decide) hq).trans (by decide)) hsq
  · have hcard := odd_order q (by
      rw [(parameters q (by decide : Nat.Prime 7) one_ne_zero (hq.trans (pow_one 7).symm)).1]; decide)
    rw [hq] at hcard
    refine simpleData_of_bound 12 7
      ((odd_prime_component q (by decide : Nat.Prime 7) (by decide) hq).trans (by decide)) (by decide)
      (fun K hK => ?_) budgets.1 hsq
    refine CFSGTypeARankTwoCardTwo.prime_le_proper_index 7 (by decide) ?_ K hK
    have : Nat.card (CFSG.Models.A 1 q) = 168 := by omega
    rw [this]
    decide
  · have hp := (CFSGPSLTwoEvenSharpClassPacket.eight_parameters q hq).1
    refine simpleData_of_bound 27 8
      (CFSGPSLTwoEvenSharpClassPacket.eight_component_class_card_le_twentySeven q hq) (by decide)
      (fun K hK => ?_) budgets.2.1 hsq
    have hh : q.order ≤ K.index := by
      simpa only [q.card_field] using!
        CFSGPSLTwoEvenPermutationDegree.field_card_le_proper_index (F := q.Field)
          ((ringChar.eq q.Field q.prime).trans hp) K hK
    omega
  · exact simpleData_of_threeSixty (CFSGTypeARankOneCardNine.card_eq q hq)
      (CFSGPSLTwoNineOrdinaryPacket.component_class_card_le_twentyEight q hq)
      (CFSGPSLTwoNineOrdinaryPacket.proper_index_ge_six q hq) hsq

end SymmetricSubgroupAsymptotics.SimpleDataTypeARankOne
