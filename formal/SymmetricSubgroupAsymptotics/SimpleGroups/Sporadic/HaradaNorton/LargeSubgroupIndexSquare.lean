import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleRawSimpleIndex

/-! A proper subgroup `H` with `|G| < |H|^2` bounds the least proper index: `ℓ^2 < |G|`.
(The HN instances `hn_native`/`hn_old`, which used `CFSG.Sporadic.HN.Local.Main` and through it
the HNLocal orbit and census certificates, were removed on 2026-12-06; HN now uses
`HNLargeSubgroup.large_subgroup_of_equiv` in `HNActualNumericalPayload`.) -/

set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.LargeSubgroupIndexSquare
open PrimitiveSocleRawStructure

theorem of_subgroup {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (hH : H ≠ ⊤)
    (hlarge : Nat.card G < (Nat.card H)^2)
    (ell : ℕ) (hell : LeastProperIndex G ell) : ell^2 < Nat.card G := by
  have hmul := H.card_mul_index
  have hG : 0 < Nat.card G := Nat.card_pos
  have hi : 0 < H.index := by nlinarith
  have hsmall : H.index < Nat.card H := by nlinarith
  have hsquare : H.index^2 < Nat.card G := by
    have hh := Nat.mul_lt_mul_of_pos_left hsmall hi
    nlinarith
  exact (Nat.pow_le_pow_left (hell.2 H hH) 2).trans_lt hsquare

end SymmetricSubgroupAsymptotics.LargeSubgroupIndexSquare
