import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.ClassEquation

/-! For a Sylow `p`-subgroup `P`: every class of `p`-elements meets `P`, and any other element `x` has a power `y` of prime
order `q ≠ p`, with `C(x) ≤ C(y)`. So if all these centralizers have at most `M` elements, then `k(G) ≤ |P| + M`. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.ClassNumberCentralizerBound
open Subgroup

variable {G : Type*} [Group G] [Finite G]

theorem carrier_card (x : G) : Nat.card (ConjClasses.mk x).carrier * Nat.card (centralizer {x}) = Nat.card G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) x
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ConjAct.orbit_eq_carrier_conjClasses] at h
  rw [← Nat.card_congr (ConjAct.ofConjAct (G := G)).toEquiv, ← h]
  congr 1
  rw [ConjAct.stabilizer_eq_centralizer]
  rfl

/-- If `s` is a set of classes of elements whose centralizers have at most `M` elements, then `s` has at most `M` elements. -/
theorem ncard_le {s : Set (ConjClasses G)} {M : ℕ} (h : ∀ x : G, ConjClasses.mk x ∈ s → Nat.card (centralizer {x}) ≤ M) :
    s.ncard ≤ M := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hsum : ∑ c : ConjClasses G, Nat.card c.carrier = Nat.card G := by
    rw [← Group.sum_card_conj_classes_eq_card G, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun c _ => Nat.card_coe_set_eq _
  have hle : ∑ c ∈ s.toFinset, Nat.card G ≤ ∑ c ∈ s.toFinset, Nat.card c.carrier * M := by
    refine Finset.sum_le_sum fun c hc => ?_
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
    rw [← carrier_card x]
    exact Nat.mul_le_mul_left _ (h x (Set.mem_toFinset.mp hc))
  rw [Finset.sum_const, smul_eq_mul, ← Finset.sum_mul, ← Set.ncard_eq_toFinset_card'] at hle
  have h2 : ∑ c ∈ s.toFinset, Nat.card c.carrier ≤ Nat.card G :=
    hsum ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hG : 0 < Nat.card G := Nat.card_pos
  refine Nat.le_of_mul_le_mul_right (hle.trans ((Nat.mul_le_mul_right M h2).trans_eq (Nat.mul_comm _ _))) hG

theorem card_conjClasses_le {p M : ℕ} (hp : p.Prime) (P : Sylow p G)
    (hM : ∀ q : ℕ, q.Prime → q ≠ p → ∀ y : G, orderOf y = q → Nat.card (centralizer {y}) ≤ M) :
    Nat.card (ConjClasses G) ≤ Nat.card P + M := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let s : Set (ConjClasses G) := Set.range fun x : P => ConjClasses.mk (x : G)
  have h1 : s.ncard ≤ Nat.card P := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_surjective (Set.rangeFactorization fun x : P => ConjClasses.mk (x : G))
      Set.rangeFactorization_surjective
  have h2 : sᶜ.ncard ≤ M := by
    refine ncard_le fun x hx => ?_
    by_cases hpow : ∃ k, orderOf x = p ^ k
    · exfalso
      obtain ⟨k, hk⟩ := hpow
      have hpg : IsPGroup p (zpowers x) := IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, hk])
      obtain ⟨Q, hQ⟩ := hpg.exists_le_sylow
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q P
      refine hx ⟨⟨g * x * g⁻¹, ?_⟩, ?_⟩
      · change g * x * g⁻¹ ∈ (P : Subgroup G)
        rw [← hg]
        exact ⟨x, hQ (mem_zpowers x), rfl⟩
      · exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g⁻¹, by group⟩)
    · obtain ⟨q, hq, hqx, hqp⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ orderOf x ∧ q ≠ p := by
        by_contra hcon
        push Not at hcon
        exact hpow ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos x).ne' fun {d} hd hdx => hcon d hd hdx⟩
      obtain ⟨m, hm⟩ := hqx
      have hm0 : m ≠ 0 := by
        rintro rfl
        exact (orderOf_pos x).ne' (hm.trans (Nat.mul_zero q))
      have hy : orderOf (x ^ m) = q := by
        rw [orderOf_pow_of_dvd hm0 ⟨q, hm.trans (Nat.mul_comm _ _)⟩, hm, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)]
      refine le_trans (card_le_of_le ?_) (hM q hq hqp (x ^ m) hy)
      intro g hg
      rw [mem_centralizer_singleton_iff] at hg ⊢
      exact (show Commute g x from hg).pow_right m
  calc Nat.card (ConjClasses G) = s.ncard + sᶜ.ncard := (Set.ncard_add_ncard_compl s).symm
    _ ≤ _ := Nat.add_le_add h1 h2

end SymmetricSubgroupAsymptotics.ClassNumberCentralizerBound
