module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.FinitePermutationSmallOuterIndexPacket
public import CFSG.Sporadic.Schreier.PairJ2Pairs

@[expose] public section

/-! The actual native J2 carrier, without an old-presentation bridge. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeJTwoSufficientIndex
open PrimitiveSocleRawStructure CFSG.Sporadic.Schreier
abbrev G := CFSG.Blueprint.NativeSporadic.J2
local instance : Finite G := CFSG.Sporadic.J2.fam_j2_simplicity.1
local instance : IsSimpleGroup G := CFSG.Sporadic.J2.fam_j2_simplicity.2.2

def rho : G →* Equiv.Perm (Fin 315) := j2P.subtype.comp j2PermEquiv.toMonoidHom

theorem rho_injective : Function.Injective rho :=
  Subtype.val_injective.comp j2PermEquiv.injective

theorem least_index_le_315 (ell : ℕ) (hell : LeastProperIndex G ell) : ell ≤ 315 :=
  FinitePermutationSmallOuterIndexPacket.least_index_le_degree rho rho_injective ell hell

theorem index_square (ell : ℕ) (hell : LeastProperIndex G ell) :
    ell ^ 2 < Nat.card G := by
  rw [card_j2]
  exact (Nat.pow_le_pow_left (least_index_le_315 ell hell) 2).trans_lt
    (by decide : (315 : ℕ) ^ 2 < 604800)

theorem outer_card_le_two : Nat.card (Outer G) ≤ 2 := AT_J2_Schreier.1

theorem sufficient_index (ell : ℕ) (hell : LeastProperIndex G ell) :
    ell ^ 2 < Nat.card G ∧ SufficientOuterOrderBudget ell (Nat.card (Outer G)) := by
  apply FinitePermutationSmallOuterIndexPacket.sufficient_index rho rho_injective
  · rw [card_j2]
    decide
  · exact outer_card_le_two
  · exact hell
end SymmetricSubgroupAsymptotics.NativeJTwoSufficientIndex
