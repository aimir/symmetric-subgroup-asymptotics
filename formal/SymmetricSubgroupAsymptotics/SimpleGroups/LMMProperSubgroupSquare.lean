import SymmetricSubgroupAsymptotics.SimpleGroups.LeastProperIndexPermutationBound

/-! A large proper subgroup proves the strict numerical square without enumerating
its coset action. Concrete sporadic applications must supply genuine subgroup facts. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.LMMProperSubgroupSquare
open PrimitiveSocleRawStructure

theorem index_square_lt_card {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (hlarge : Nat.card G < (Nat.card H) ^ 2) :
    H.index ^ 2 < Nat.card G := by
  have hprod : Nat.card H * H.index < Nat.card H * Nat.card H := by
    simpa only [H.card_mul_index, pow_two] using hlarge
  have hindex : H.index < Nat.card H := Nat.lt_of_mul_lt_mul_left hprod
  have hpos : 0 < H.index := Nat.pos_of_ne_zero H.index_ne_zero_of_finite
  have hsquare := Nat.mul_lt_mul_of_pos_left hindex hpos
  simpa only [H.index_mul_card, pow_two] using hsquare

theorem least_index_square {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (hproper : H ≠ ⊤)
    (hlarge : Nat.card G < (Nat.card H) ^ 2)
    (ell : ℕ) (hell : LeastProperIndex G ell) : ell ^ 2 < Nat.card G :=
  (Nat.pow_le_pow_left (hell.2 H hproper) 2).trans_lt (index_square_lt_card H hlarge)

end SymmetricSubgroupAsymptotics.LMMProperSubgroupSquare
