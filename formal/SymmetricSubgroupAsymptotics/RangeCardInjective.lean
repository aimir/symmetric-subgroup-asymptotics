module
public import CFSG.Sporadic.Bridge.HomSurj
public section
namespace CFSG.Sporadic.Bridge

theorem injective_of_le_range_card {P N : Type*} [Group P] [Group N] [Finite P]
    {H : Subgroup N} (φ : P →* N) (hH : H ≤ φ.range) {k : ℕ}
    (hP : Nat.card P ≤ k) (hk : k ≤ Nat.card H) : Function.Injective φ := by
  letI : Finite φ.range := Finite.of_surjective _ φ.rangeRestrict_surjective
  have hc : Nat.card P ≤ Nat.card φ.range :=
    hP.trans (hk.trans (Subgroup.card_le_of_le hH))
  have hi : Function.Injective φ.rangeRestrict :=
    (φ.rangeRestrict_surjective.bijective_of_nat_card_le hc).1
  intro x y hxy
  exact hi (Subtype.ext hxy)

end CFSG.Sporadic.Bridge
