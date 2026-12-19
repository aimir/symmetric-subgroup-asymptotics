module

public import SymmetricSubgroupAsymptotics.Nonbinary.Ternary.TernaryDegreeFourClosure

@[expose] public section

/-!
# Literal top geometries in the high degree-twelve branch

The saturated minimal-block reduction already gives a rank-one original
normal top image.  On four blocks this forces the literal natural `A₄`
action.  On three blocks it forces a 3-group; faithful transitivity then
forces its order to be exactly three.  These are the two action geometries
needed by the prime-base and `V₄`-block owner arguments.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics

/-- A finite faithful transitive three-point 3-group has order three. -/
theorem transitiveThreePoint_threePGroup_card
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    [FaithfulSMul G X] [MulAction.IsPretransitive G X]
    (hDegree : Nat.card X = 3) (hG : IsPGroup 3 G) :
    Nat.card G = 3 := by
  let x : X := Classical.choice (Nat.card_pos_iff.mp (by omega)).1
  have hIndex : (MulAction.stabilizer G x).index = 3 := by
    simpa only [hDegree] using MulAction.index_stabilizer_of_transitive G x
  have hMul := (MulAction.stabilizer G x).card_mul_index
  have hLower : 3 ≤ Nat.card G := by
    have hPos : 0 < Nat.card (MulAction.stabilizer G x) := Nat.card_pos
    rw [hIndex] at hMul
    omega
  have hUpper : Nat.card G ≤ 6 := by
    let e : X ≃ Fin 3 := Finite.equivFinOfCardEq hDegree
    let U := labelledActionImage (A := G) e
    have hU : Nat.card U ≤ 6 := by
      have h := Subgroup.card_le_card_group U
      norm_num [Nat.card_eq_fintype_card, Fintype.card_perm] at h ⊢
      exact h
    calc
      Nat.card G = Nat.card U := Nat.card_congr (faithfulLabelledActionEquiv e).toEquiv
      _ ≤ 6 := hU
  obtain ⟨k, hk⟩ := hG.exists_card_eq
  have hkPos : 0 < k := by
    by_contra h
    have hkZero : k = 0 := by omega
    rw [hkZero, pow_zero] at hk
    omega
  have hkLe : k ≤ 1 := by
    by_contra h
    have hp : 3 ^ 2 ≤ 3 ^ k :=
      Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by omega)
    rw [← hk] at hp
    omega
  have hkOne : k = 1 := by omega
  simpa only [hkOne, pow_one] using hk

end SymmetricSubgroupAsymptotics

end
