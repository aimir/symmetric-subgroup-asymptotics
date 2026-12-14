import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.FinitePresentationCompleteCosetCover
import Mathlib.Algebra.Group.Subgroup.Ker

noncomputable section
namespace SymmetricSubgroupAsymptotics.FinitePresentationImageSubgroupCover
open FinitePresentationCosetLink FinitePresentationCompleteCosetCover

/-- A finite source subgroup image and a complete right-coset Link certificate
bound the target group without assuming the target finite or simple, or the
subgroup map injective. -/
theorem finite_and_card_le {A G ι : Type*} [Group A] [Group G] [Finite A]
    (f : A →* G) (g : ι → G) {n : ℕ} (reps : Fin n → Word ι)
    (C : Certificate f.range g reps) (hg : Function.Surjective (eval g)) :
    Finite G ∧ Nat.card G ≤ Nat.card A * n := by
  letI : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have hRange : Nat.card f.range ≤ Nat.card A :=
    Nat.card_le_card_of_surjective f.rangeRestrict f.rangeRestrict_surjective
  obtain ⟨hfin,hcard⟩ := FinitePresentationCompleteCosetCover.finite_and_card_le f.range g reps C hg
  exact ⟨hfin,hcard.trans (Nat.mul_le_mul_right n hRange)⟩

/-- Numerical specialization: an image of an order-7920 group with twelve
right cosets suffices for an unconditional 95040 upper bound. -/
theorem finite_and_card_le_95040 {A G ι : Type*} [Group A] [Group G] [Finite A]
    (hA : Nat.card A=7920) (f : A →* G) (g : ι → G) (reps : Fin 12 → Word ι)
    (C : Certificate f.range g reps) (hg : Function.Surjective (eval g)) :
    Finite G ∧ Nat.card G ≤ 95040 := by
  obtain ⟨hfin,hcard⟩ := finite_and_card_le f g reps C hg
  refine ⟨hfin,?_⟩
  simpa only [hA] using hcard

end SymmetricSubgroupAsymptotics.FinitePresentationImageSubgroupCover
