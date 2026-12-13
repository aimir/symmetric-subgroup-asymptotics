import SymmetricSubgroupAsymptotics.GroupTheory.SylowTwoNormalizerOfOddOrderSolvability
import Mathlib.GroupTheory.OrderOfElement
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.FiniteTwoPowerGoodSylow
open CFSGReduction
theorem zpowers_isPGroup_two_of_pow {G : Type*} [Group G]
    (g : G) (k : ℕ) (hpow : g ^ (2 ^ k) = 1) :
    IsPGroup 2 (Subgroup.zpowers g) := by
  have hd : Nat.card (Subgroup.zpowers g) ∣ 2 ^ k := by
    rw [Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one hpow
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact IsPGroup.of_card hj

theorem goodSylowTwo_of_two_power_generators {G : Type} [Group G] [Finite G]
    (hodd : SylowTwoNormalizerOfOddOrderSolvability.OddOrderSolvability) (x y : G) (k l : ℕ)
    (hx : x ^ (2 ^ k) = 1) (hy : y ^ (2 ^ l) = 1)
    (hgen : Subgroup.closure ({x, y} : Set G) = ⊤) : GoodSylowPrime G 2 := by
  apply SylowTwoNormalizerOfOddOrderSolvability.goodSylowTwo_of_two_binary_subgroups hodd
    (Subgroup.zpowers x) (Subgroup.zpowers y)
    (zpowers_isPGroup_two_of_pow x k hx) (zpowers_isPGroup_two_of_pow y l hy)
  apply top_unique
  rw [← hgen]
  apply (Subgroup.closure_le _).mpr
  intro z hz
  rcases Set.mem_insert_iff.mp hz with hzx | hz
  · subst z
    exact Subgroup.mem_sup_left (Subgroup.mem_zpowers x)
  · have hz : z = y := Set.mem_singleton_iff.mp hz
    subst z
    exact Subgroup.mem_sup_right (Subgroup.mem_zpowers y)


end SymmetricSubgroupAsymptotics.FiniteTwoPowerGoodSylow
