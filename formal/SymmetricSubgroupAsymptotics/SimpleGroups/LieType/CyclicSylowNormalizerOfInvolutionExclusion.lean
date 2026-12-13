import SymmetricSubgroupAsymptotics.SimpleGroups.CyclicSylowNormalizerSolvable
import CFSG.FeitThompson.OddOrderTheorem
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Exclusion from FULL involution centralizers proves that the FULL
centralizer of a nontrivial p-subgroup is odd. Actual Feit--Thompson then
makes it soluble. Cyclicity is required only for the normalizer upgrade.
There is no generation conclusion, and no classification premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CyclicSylowNormalizerOfInvolutionExclusion
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

theorem centralizer_odd (Q : Subgroup G) (hpQ : p ∣ Nat.card Q)
    (hex : ∀ t : G, orderOf t = 2 →
      ¬ p ∣ Nat.card (Subgroup.centralizer ({t} : Set G))) :
    Odd (Nat.card (Subgroup.centralizer (Q : Set G))) := by
  by_contra hn
  have htwo : 2 ∣ Nat.card (Subgroup.centralizer (Q : Set G)) :=
    (Nat.not_odd_iff_even.mp hn).two_dvd
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card'
    (G := Subgroup.centralizer (Q : Set G)) 2 htwo
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Q) p hpQ
  have htc : orderOf (t : G) = 2 := by
    rw [Subgroup.orderOf_coe]
    exact ht
  have hxc : (x : G) ∈ Subgroup.centralizer ({(t : G)} : Set G) := by
    apply Subgroup.mem_centralizer_singleton_iff.2
    exact Subgroup.mem_centralizer_iff.1 t.property x x.property
  let y : Subgroup.centralizer ({(t : G)} : Set G) := ⟨x, hxc⟩
  have hy : orderOf y = p := by
    rw [← Subgroup.orderOf_coe y, Subgroup.orderOf_coe x]
    exact hx
  apply hex t htc
  simpa only [hy] using! orderOf_dvd_natCard y

theorem normalizer_soluble (Q : Subgroup G) [IsCyclic Q]
    (hpQ : p ∣ Nat.card Q)
    (hex : ∀ t : G, orderOf t = 2 →
      ¬ p ∣ Nat.card (Subgroup.centralizer ({t} : Set G))) :
    Group.IsSolvable (Subgroup.normalizer (Q : Set G)) :=
  CyclicSylowNormalizerSolvable.of_centralizer Q
    (CFSG.FeitThompson.isSolvable_of_odd_natCard _ (centralizer_odd Q hpQ hex))

theorem sylow_normalizer_soluble (P : Sylow p G)
    (hvaluation : (Nat.card G).factorization p = 1)
    (hex : ∀ t : G, orderOf t = 2 →
      ¬ p ∣ Nat.card (Subgroup.centralizer ({t} : Set G))) :
    Group.IsSolvable (Subgroup.normalizer (P : Set G)) := by
  have hcard : Nat.card P = p := by
    rw [P.card_eq_multiplicity, hvaluation, pow_one]
  letI : IsCyclic (P : Subgroup G) := isCyclic_of_prime_card hcard
  exact normalizer_soluble (P : Subgroup G) (by rw [hcard]) hex
end SymmetricSubgroupAsymptotics.CyclicSylowNormalizerOfInvolutionExclusion
