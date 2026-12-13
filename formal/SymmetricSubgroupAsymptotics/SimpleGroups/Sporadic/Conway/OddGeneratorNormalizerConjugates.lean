import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic

/-! A generation theorem only: no assertion of normalizer solubility.
The odd-power hypothesis is discharged by a proved odd order of b.
The cyclic containment/cardinality inputs below are ordinary subgroup data,
and are not a replacement for the missing concrete solubility theorem. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.OddGeneratorNormalizerConjugates
variable {G : Type*} [Group G]

theorem eq_top_of_product_mem (a b : G) (k : ℕ) (ha : a ^ 2 = 1)
    (hb : b ^ (2 * k + 1) = 1)
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤)
    (H : Subgroup G) (hr : a * b ∈ H)
    (hrc : b⁻¹ * (a * b) * b ∈ H) : H = ⊤ := by
  have hsq : b ^ 2 ∈ H := by
    have hmul := H.mul_mem hr hrc
    have heq : (a * b) * (b⁻¹ * (a * b) * b) = b ^ 2 := by
      calc
        _ = (a ^ 2) * (b ^ 2) := by simp only [pow_two]; group
        _ = b ^ 2 := by rw [ha, one_mul]
    exact heq ▸ hmul
  have hrecover : (b ^ 2) ^ (k + 1) = b := by
    rw [← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      pow_add, hb, one_mul, pow_one]
  have hbH : b ∈ H := hrecover ▸ H.pow_mem hsq (k + 1)
  have haH : a ∈ H := by
    have h := H.mul_mem hr (H.inv_mem hbH)
    simpa only [mul_inv_cancel_right] using h
  apply top_unique
  rw [← hgen]
  apply (Subgroup.closure_le (K := H)).2
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨haH, hbH⟩

theorem normalizer_join_of_mem (a b : G) (k : ℕ) (ha : a ^ 2 = 1)
    (hb : b ^ (2 * k + 1) = 1)
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤)
    (Q : Subgroup G) (hr : a * b ∈ Subgroup.normalizer (Q : Set G)) :
    Subgroup.normalizer (Q : Set G) ⊔
      (Subgroup.normalizer (Q : Set G)).map
        (MulAut.conj b⁻¹).toMonoidHom = ⊤ := by
  apply eq_top_of_product_mem a b k ha hb hgen
  · exact Subgroup.mem_sup_left hr
  · exact Subgroup.mem_sup_right ⟨a * b, hr, by simp [MulAut.conj_apply]⟩

theorem mem_normalizer_of_le_zpowers (r : G) (Q : Subgroup G)
    (hQ : Q ≤ Subgroup.zpowers r) : r ∈ Subgroup.normalizer (Q : Set G) := by
  apply Subgroup.centralizer_le_normalizer (Q : Set G)
  rw [Subgroup.mem_centralizer_iff]
  intro x hx
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hQ hx)
  simpa only [zpow_one] using zpow_mul_comm r z 1

theorem sylow_normalizer_join_of_cyclic_card [Finite G] {p : ℕ}
    [Fact p.Prime] (a b : G) (k : ℕ) (ha : a ^ 2 = 1)
    (hb : b ^ (2 * k + 1) = 1)
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤)
    (Q : Subgroup G) (hQ : Q ≤ Subgroup.zpowers (a * b))
    (hcard : Nat.card Q = p ^ (Nat.card G).factorization p) :
    ∃ P : Sylow p G,
      Subgroup.normalizer (P : Set G) ⊔
        (Subgroup.normalizer (P : Set G)).map
          (MulAut.conj b⁻¹).toMonoidHom = ⊤ := by
  exact ⟨Sylow.ofCard Q hcard,
    normalizer_join_of_mem a b k ha hb hgen Q
      (mem_normalizer_of_le_zpowers (a * b) Q hQ)⟩

theorem sylow_normalizer_join_of_prime_product [Finite G] {p : ℕ}
    [Fact p.Prime] (a b : G) (k : ℕ) (ha : a ^ 2 = 1)
    (hb : b ^ (2 * k + 1) = 1)
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤)
    (hr : orderOf (a * b) = p) (hp : (Nat.card G).factorization p = 1) :
    ∃ P : Sylow p G,
      Subgroup.normalizer (P : Set G) ⊔
        (Subgroup.normalizer (P : Set G)).map
          (MulAut.conj b⁻¹).toMonoidHom = ⊤ := by
  apply sylow_normalizer_join_of_cyclic_card a b k ha hb hgen
    (Subgroup.zpowers (a * b)) le_rfl
  rw [Nat.card_zpowers, hr, hp, pow_one]

end SymmetricSubgroupAsymptotics.OddGeneratorNormalizerConjugates
