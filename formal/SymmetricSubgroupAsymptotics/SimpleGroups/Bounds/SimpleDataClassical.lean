import SymmetricSubgroupAsymptotics.Primitive.PrimitiveNonaffineBudget
import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.CFSGUnitaryCompleteScaledClassPacket
import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.CFSGUnitaryAdmissibleIndexSquare
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.B.CFSGOrthogonalBOddScaledClassPacket
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.B.CFSGOrthogonalBSimpleIndexBounds
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.B.CFSGOrthogonalBCharTwoProjectiveEquiv
import SymmetricSubgroupAsymptotics.SimpleGroups.Symplectic.CFSGSymplecticCharTwoCompleteScaledClassPacket
import SymmetricSubgroupAsymptotics.SimpleGroups.Symplectic.CFSGSymplecticLeastIndexSquare
import SymmetricSubgroupAsymptotics.SimpleGroups.Symplectic.CFSGSymplecticProjectiveRealization
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.CFSGOddSymplecticPointScaledClassPacket
import SymmetricSubgroupAsymptotics.SimpleGroups.Symplectic.CFSGSymplecticOddRankTwoScaledClassPacket
import SymmetricSubgroupAsymptotics.SimpleGroups.Symplectic.CFSGSymplecticFieldFourPuncturedClassPacket
import SymmetricSubgroupAsymptotics.SimpleGroups.Symplectic.CFSGSymplecticBinaryRankTwoScaledTail
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDScaledClassPacket
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDIndexSquare
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.TwistedD.CFSGTwistedDBinaryPuncturedClassPacket
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.TwistedD.CFSGTwistedDIndexSquare
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGClassificationTransport

/-! The class-number data of the classical simple groups other than the linear ones. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SimpleDataClassical
open PrimitiveNonaffineBudget PrimitiveSocleRawStructure CFSGReduction
open CFSGSymplecticSerreMatrices (elementaryProjective serreProjectiveEquivElementaryProjective)

theorem unitary (r : ℕ) (hr : 2 ≤ r) (q : CFSG.PrimePower) (hsmall : r = 2 → q.order ≠ 2)
    [IsSimpleGroup (CFSG.Models.TwistedA r q)] [Finite (CFSG.Models.TwistedA r q)]
    (hn : ¬IsMulCommutative (CFSG.Models.TwistedA r q)) : SimpleData (CFSG.Models.TwistedA r q) :=
  simpleData_of_packet
    (CFSGUnitaryCompleteScaledClassPacket.scaled_class_cube_le_proper_index r hr q hsmall hn)
    (CFSGTwistedAUnitaryCoordinates.twistedA_admissible_leastIndex_square_lt r hr q hsmall)

/-- The symplectic groups of rank at least three in characteristic two. -/
theorem symplectic_charTwo (s : ℕ) (q : CFSG.PrimePower) (hp : q.prime = 2)
    [IsSimpleGroup (elementaryProjective q.Field (s + 3))] [Finite (elementaryProjective q.Field (s + 3))]
    (hn : ¬IsMulCommutative (elementaryProjective q.Field (s + 3))) :
    SimpleData (elementaryProjective q.Field (s + 3)) :=
  simpleData_of_packet
    (CFSGSymplecticCharTwoCompleteScaledClassPacket.elementary_scaled_class_cube_le_proper_index
      (s + 3) (by omega) q hp hn)
    (CFSGSymplecticSerreMatrices.elementary_leastProperIndex_square_lt_card q.Field (s + 2) (by omega) (by omega))

theorem typeB (r : ℕ) (hr : 3 ≤ r) (q : CFSG.PrimePower)
    [IsSimpleGroup (CFSG.Models.B r q)] [Finite (CFSG.Models.B r q)]
    (hn : ¬IsMulCommutative (CFSG.Models.B r q)) : SimpleData (CFSG.Models.B r q) := by
  by_cases hp : q.prime = 2
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s + 3 := ⟨r - 3, by omega⟩
    letI : CharP q.Field 2 := by rw [← hp]; infer_instance
    let e : CFSG.Models.B (s + 3) q ≃* elementaryProjective q.Field (s + 3) :=
      CFSGOrthogonalBSerreMatrices.serreProjectiveEquivSymplecticProjective_charTwo
        q.Field (s + 2) (by omega)
    letI : IsSimpleGroup (elementaryProjective q.Field (s + 3)) := e.symm.isSimpleGroup
    letI : Finite (elementaryProjective q.Field (s + 3)) := Finite.of_equiv _ e.toEquiv
    exact (symplectic_charTwo s q hp (fun h => hn ((isMulCommutative_congr e).mpr h))).congr e
  · exact simpleData_of_packet
      (CFSGOrthogonalBOddScaledClassPacket.typeB_scaled_class_cube_le_proper_index r hr q hp hn)
      (fun ell hell => (typeB_simpleIndexBounds r hr q ell hell).1)

theorem typeC (r : ℕ) (hr : 2 ≤ r) (q : CFSG.PrimePower) (hsmall : r = 2 → q.order ≠ 2)
    [IsSimpleGroup (CFSG.Models.C r q)] [Finite (CFSG.Models.C r q)]
    (hn : ¬IsMulCommutative (CFSG.Models.C r q)) : SimpleData (CFSG.Models.C r q) := by
  by_cases hp : q.prime = 2
  · by_cases hr3 : 3 ≤ r
    · obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s + 3 := ⟨r - 3, by omega⟩
      let e : CFSG.Models.C (s + 3) q ≃* elementaryProjective q.Field (s + 3) :=
        serreProjectiveEquivElementaryProjective q.Field (s + 2)
      letI : IsSimpleGroup (elementaryProjective q.Field (s + 3)) := e.symm.isSimpleGroup
      letI : Finite (elementaryProjective q.Field (s + 3)) := Finite.of_equiv _ e.toEquiv
      exact (symplectic_charTwo s q hp (fun h => hn ((isMulCommutative_congr e).mpr h))).congr e
    · obtain rfl : r = 2 := by omega
      have hq := hsmall rfl
      refine simpleData_of_packet (fun K hK => ?_)
        (typeC_leastProperIndex_square_lt_card 2 q (by decide) (by intro _; exact hq))
      by_cases hlarge : 8 ≤ q.order
      · exact CFSGSymplecticBinaryRankTwoScaledTail.scaled_class_cube_le_proper_index q hp hlarge hn K hK
      · have hqpow : q.order = 2 ^ q.exponent := by change q.prime ^ q.exponent = _; rw [hp]
        have hpos := q.exponent_pos
        have hf : q.exponent ≤ 2 := by
          by_contra hh
          have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ q.exponent by omega)
          rw [← hqpow] at hpow
          exact hlarge hpow
        have hq4 : q.order = 4 := by
          have : q.exponent = 1 ∨ q.exponent = 2 := by omega
          rcases this with h | h
          · exact absurd (by rw [hqpow, h, pow_one]) hq
          · rw [hqpow, h]; norm_num
        exact CFSGSymplecticFieldFourPuncturedClassPacket.scaled_class_cube_le_proper_index q hq4 K hK
  · have hp3 : 3 ≤ q.prime := by have := q.prime_isPrime.two_le; omega
    have hq3 : 3 ≤ q.order := hp3.trans (Nat.le_self_pow q.exponent_pos.ne' q.prime)
    by_cases hr3 : 3 ≤ r
    · exact simpleData_of_packet
        (CFSGOddSymplecticPointScaledClassPacket.typeC_scaled_class_cube_le_proper_index r hr3 q hp hn)
        (typeC_leastProperIndex_square_lt_card r q hr (by intro _; omega))
    · obtain rfl : r = 2 := by omega
      exact simpleData_of_packet
        (CFSGSymplecticOddRankTwoScaledClassPacket.scaled_class_cube_le_proper_index q hp hn)
        (typeC_leastProperIndex_square_lt_card 2 q (by decide) (by intro _; omega))

theorem typeD (r : ℕ) (hr : 4 ≤ r) (q : CFSG.PrimePower)
    [IsSimpleGroup (CFSG.Models.D r q)] [Finite (CFSG.Models.D r q)]
    (hn : ¬IsMulCommutative (CFSG.Models.D r q)) : SimpleData (CFSG.Models.D r q) :=
  simpleData_of_packet
    (CFSGOrthogonalDScaledClassPacket.typeD_scaled_class_cube_le_proper_index r hr q hn)
    (typeD_leastProperIndex_square_lt_card r q hr)

theorem typeTwistedD (r : ℕ) (hr : 4 ≤ r) (q : CFSG.PrimePower)
    [IsSimpleGroup (CFSG.Models.TwistedD r q)] [Finite (CFSG.Models.TwistedD r q)]
    (hn : ¬IsMulCommutative (CFSG.Models.TwistedD r q)) : SimpleData (CFSG.Models.TwistedD r q) := by
  by_cases h : r = 4 ∧ q.order = 2
  · obtain ⟨rfl, hq⟩ := h
    exact simpleData_of_packet
      (CFSGTwistedDBinaryPuncturedClassPacket.scaled_class_cube_le_proper_index q hq hn)
      (typeTwistedD_leastProperIndex_square_lt_card 4 q (by decide))
  · exact simpleData_of_packet
      (CFSGOrthogonalDScaledClassPacket.typeTwistedD_scaled_class_cube_le_proper_index r hr q hn h)
      (typeTwistedD_leastProperIndex_square_lt_card r q hr)

end SymmetricSubgroupAsymptotics.SimpleDataClassical
