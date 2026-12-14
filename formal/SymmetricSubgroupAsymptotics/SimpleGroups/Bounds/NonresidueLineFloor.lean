import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.CubicWitnessFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.HeisLocalDegreeBound

/-! `5^(1+2)` with an element that acts on the quotient by the centre as `x ↦ y`, `y ↦ x ^ 3`. Since 3 is not a square
modulo 5, it fixes no line, so every proper subgroup of a simple group has index at least 50. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.NonresidueLineFloor
open Subgroup SimpleIndexFloor CFSG.SectionRank.LocalWitness
open scoped commutatorElement

section
variable {G : Type*} [Group G] {x y h : G}

theorem pow_five (hx : x ^ 5 = 1) (hzx : Commute ⁅x, y⁆ x) : ⁅x, y⁆ ^ 5 = 1 := by
  rw [commutator_pow_eq hzx, hx, commutatorElement_one_left]

theorem swap (hx : x ^ 5 = 1) (hzx : Commute ⁅x, y⁆ x) (hzy : Commute ⁅x, y⁆ y) (i j : ℕ) :
    y ^ j * x ^ i = x ^ i * y ^ j * ⁅x, y⁆ ^ (4 * i * j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hc : Commute (⁅x, y⁆ ^ (4 * i)) (y ^ j) := (hzy.pow_left _).pow_right _
    calc y ^ (j + 1) * x ^ i = y * (y ^ j * x ^ i) := by rw [pow_succ', mul_assoc]
      _ = y * x ^ i * y ^ j * ⁅x, y⁆ ^ (4 * i * j) := by rw [ih]; simp only [mul_assoc]
      _ = x ^ i * y * (⁅x, y⁆ ^ (4 * i) * y ^ j) * ⁅x, y⁆ ^ (4 * i * j) := by
        rw [y_mul_x_pow (by decide) hzx hzy (pow_five hx hzx)]; simp only [mul_assoc]
      _ = _ := by
        rw [hc.eq, show 4 * i * (j + 1) = 4 * i + 4 * i * j by ring, pow_add ⁅x, y⁆, pow_succ' y]; simp only [mul_assoc]

theorem mul_form (hx : x ^ 5 = 1) (hzx : Commute ⁅x, y⁆ x) (hzy : Commute ⁅x, y⁆ y) (i j c i' j' c' : ℕ) :
    x ^ i * y ^ j * ⁅x, y⁆ ^ c * (x ^ i' * y ^ j' * ⁅x, y⁆ ^ c') =
      x ^ (i + i') * y ^ (j + j') * ⁅x, y⁆ ^ (4 * i' * j + c + c') := by
  have h1 : Commute (⁅x, y⁆ ^ c) (x ^ i') := (hzx.pow_left _).pow_right _
  have h2 : Commute (⁅x, y⁆ ^ (4 * i' * j + c)) (y ^ j') := (hzy.pow_left _).pow_right _
  calc x ^ i * y ^ j * ⁅x, y⁆ ^ c * (x ^ i' * y ^ j' * ⁅x, y⁆ ^ c')
      = x ^ i * y ^ j * (⁅x, y⁆ ^ c * x ^ i') * y ^ j' * ⁅x, y⁆ ^ c' := by simp only [mul_assoc]
    _ = x ^ i * (y ^ j * x ^ i') * ⁅x, y⁆ ^ c * y ^ j' * ⁅x, y⁆ ^ c' := by rw [h1.eq]; simp only [mul_assoc]
    _ = x ^ i * x ^ i' * y ^ j * (⁅x, y⁆ ^ (4 * i' * j + c) * y ^ j') * ⁅x, y⁆ ^ c' := by
      rw [swap hx hzx hzy, pow_add ⁅x, y⁆ (4 * i' * j) c]; simp only [mul_assoc]
    _ = _ := by rw [h2.eq, pow_add x, pow_add y, pow_add ⁅x, y⁆ (4 * i' * j + c) c']; simp only [mul_assoc]

theorem exponent (hx : x ^ 5 = 1) (hy : y ^ 5 = 1) (hzx : Commute ⁅x, y⁆ x) (hzy : Commute ⁅x, y⁆ y) (i j c : ℕ) :
    (x ^ i * y ^ j * ⁅x, y⁆ ^ c) ^ 5 = 1 := by
  rw [pow_succ, pow_succ, pow_succ, pow_two, mul_form hx hzx hzy, mul_form hx hzx hzy, mul_form hx hzx hzy, mul_form hx hzx hzy,
    show i + i + i + i + i = 5 * i by ring, show j + j + j + j + j = 5 * j by ring, pow_mul x, pow_mul y, hx, hy, one_pow, one_pow,
    show 4 * i * (j + j + j + j) + (4 * i * (j + j + j) + (4 * i * (j + j) + (4 * i * j + c + c) + c) + c) + c =
      5 * (8 * i * j + c) by ring, pow_mul, pow_five hx hzx, one_pow, one_mul, one_mul]

theorem conj_form (hx : x ^ 5 = 1) (hzx : Commute ⁅x, y⁆ x) (hzy : Commute ⁅x, y⁆ y)
    (hhx : h * x * h⁻¹ = x ^ 0 * y ^ 1 * ⁅x, y⁆ ^ 2) (hhy : h * y * h⁻¹ = x ^ 3 * y ^ 0 * ⁅x, y⁆ ^ 4)
    (hhz : h * ⁅x, y⁆ * h⁻¹ = ⁅x, y⁆ ^ 2) (i j c : ℕ) :
    ∃ d, h * (x ^ i * y ^ j * ⁅x, y⁆ ^ c) * h⁻¹ = x ^ (3 * j) * y ^ i * ⁅x, y⁆ ^ d := by
  have h1 : (y * ⁅x, y⁆ ^ 2) ^ i = y ^ i * ⁅x, y⁆ ^ (2 * i) := by
    rw [(hzy.symm.pow_right 2).mul_pow, ← pow_mul]
  have h2 : (x ^ 3 * ⁅x, y⁆ ^ 4) ^ j = x ^ (3 * j) * ⁅x, y⁆ ^ (4 * j) := by
    rw [((hzx.symm.pow_right 4).pow_left 3).mul_pow, ← pow_mul, ← pow_mul]
  refine ⟨4 * (3 * j) * i + 2 * i + 4 * j + 2 * c, ?_⟩
  calc h * (x ^ i * y ^ j * ⁅x, y⁆ ^ c) * h⁻¹ = (h * x * h⁻¹) ^ i * (h * y * h⁻¹) ^ j * (h * ⁅x, y⁆ * h⁻¹) ^ c := by
        rw [conj_pow, conj_pow, conj_pow]; group
    _ = x ^ 0 * y ^ i * ⁅x, y⁆ ^ (2 * i) * (x ^ (3 * j) * y ^ 0 * ⁅x, y⁆ ^ (4 * j)) * ⁅x, y⁆ ^ (2 * c) := by
        rw [hhx, hhy, hhz, pow_zero, pow_zero, one_mul, mul_one, pow_one, h1, h2, pow_mul ⁅x, y⁆ 2 c, one_mul]; simp
    _ = _ := by
        rw [mul_form hx hzx hzy, mul_assoc, ← pow_add, zero_add, add_zero]

end

theorem floor {G : Type} [Group G] [Finite G] [IsSimpleGroup G] {x y h : G} (hx : x ^ 5 = 1) (hy : y ^ 5 = 1)
    (hz : ⁅x, y⁆ ≠ 1) (hzx : Commute ⁅x, y⁆ x) (hzy : Commute ⁅x, y⁆ y)
    (hcard : Nat.card (closure ({x, y} : Set G)) = 5 ^ 3)
    (hhx : h * x * h⁻¹ = x ^ 0 * y ^ 1 * ⁅x, y⁆ ^ 2) (hhy : h * y * h⁻¹ = x ^ 3 * y ^ 0 * ⁅x, y⁆ ^ 4)
    (hhz : h * ⁅x, y⁆ * h⁻¹ = ⁅x, y⁆ ^ 2) : Floor G 50 := by
  let Q := closure ({x, y} : Set G)
  have hxQ : x ∈ Q := subset_closure (by simp)
  have hyQ : y ∈ Q := subset_closure (by simp)
  have hzQ : ⁅x, y⁆ ∈ Q := by
    rw [commutatorElement_def]
    exact Q.mul_mem (Q.mul_mem (Q.mul_mem hxQ hyQ) (Q.inv_mem hxQ)) (Q.inv_mem hyQ)
  have hform : ∀ i j d, x ^ i * y ^ j * ⁅x, y⁆ ^ d ∈ Q := fun i j d =>
    Q.mul_mem (Q.mul_mem (Q.pow_mem hxQ _) (Q.pow_mem hyQ _)) (Q.pow_mem hzQ _)
  have hz5 := pow_five hx hzx
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hoz : orderOf ⁅x, y⁆ = 5 := orderOf_eq_prime hz5 hz
  have hhQ : h ∈ normalizer (Q : Set G) := by
    have h1 : Q.map (MulAut.conj h).toMonoidHom ≤ Q := by
      rw [MonoidHom.map_closure, closure_le]
      rintro _ ⟨g, hg, rfl⟩
      rcases hg with rfl | rfl
      · change h * g * h⁻¹ ∈ Q
        rw [hhx]
        exact hform _ _ _
      · change h * g * h⁻¹ ∈ Q
        rw [hhy]
        exact hform _ _ _
    have h2 : Q.map (MulAut.conj h).toMonoidHom = Q :=
      eq_of_le_of_card_ge h1 (by rw [card_map_of_injective (MulAut.conj h).injective])
    rw [mem_normalizer_iff]
    intro g
    constructor
    · intro hg
      exact h1 ⟨g, hg, rfl⟩
    · intro hg
      have h3 : h * g * h⁻¹ ∈ Q.map (MulAut.conj h).toMonoidHom := by rw [h2]; exact hg
      obtain ⟨g', hg', h4⟩ := h3
      rwa [← (MulAut.conj h).injective (show MulAut.conj h g' = MulAut.conj h g from h4)]
  obtain ⟨hZ, hder⟩ := CubicWitnessFloor.cube_structure (Q := Q) Nat.prime_five hcard
    ⟨⟨x, hxQ⟩, ⟨y, hyQ⟩, fun h => hz (commutatorElement_eq_one_iff_mul_comm.mpr (congrArg Subtype.val h))⟩
  have hmap : Q ⊓ centralizer (Q : Set G) = (center Q).map Q.subtype := by
    ext g
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨g, h1⟩, mem_center_iff.mpr fun a => Subtype.ext (mem_centralizer_iff.mp h2 a a.2), rfl⟩
    · rintro ⟨g, h1, rfl⟩
      exact ⟨g.2, mem_centralizer_iff.mpr fun a ha => congrArg Subtype.val (mem_center_iff.mp h1 ⟨a, ha⟩)⟩
  have hZ' : Nat.card (Q ⊓ centralizer (Q : Set G) : Subgroup G) = 5 := by
    rw [hmap, card_map_of_injective Q.subtype_injective, hZ]
  have hzZ : ⁅x, y⁆ ∈ Q ⊓ centralizer (Q : Set G) := by
    refine ⟨hzQ, ?_⟩
    change ⁅x, y⁆ ∈ centralizer (Q : Set G)
    rw [← zpowers_le, le_centralizer_iff, closure_le]
    rintro g (rfl | rfl)
    · exact mem_centralizer_iff.mpr (by rintro _ ⟨n, rfl⟩; exact (hzx.zpow_left n).eq)
    · exact mem_centralizer_iff.mpr (by rintro _ ⟨n, rfl⟩; exact (hzy.zpow_left n).eq)
  have hcomm : ⁅Q, Q⁆ = Q ⊓ centralizer (Q : Set G) := by
    have h1 : ⁅Q, Q⁆ ≤ Q ⊓ centralizer (Q : Set G) := by
      rw [commutator_le]
      intro a ha b hb
      rw [hmap]
      exact ⟨_, hder ⟨a, ha⟩ ⟨b, hb⟩, rfl⟩
    refine eq_of_le_of_card_ge h1 ?_
    rw [hZ']
    have h2 : zpowers ⁅x, y⁆ ≤ ⁅Q, Q⁆ := zpowers_le.mpr (commutator_mem_commutator hxQ hyQ)
    have h3 := card_le_of_le h2
    rwa [Nat.card_zpowers, hoz] at h3
  have hb := fun K hK => HeisLocalDegreeBound.le_index_of_order_cube (S := G) (p := 5) (m := 2) Nat.prime_five (R := Q) hcard hZ'
    hcomm ?_ (t := h) hhQ ?_ K hK
  · exact fun K hK => (by decide : 50 ≤ min (2 * 5 ^ 2) (5 ^ 3)).trans (hb K hK)
  · intro r hr
    obtain ⟨i, j, k, -, -, -, rfl⟩ := mem_closure_normalForm (by decide) hx hy hzx hzy hr
    exact exponent hx hy hzx hzy i j k
  · intro k hk0 hk2 F hZF hFQ hrel hn
    obtain rfl : k = 1 := by omega
    rw [pow_one] at hn
    have hF : Nat.card F = 5 ^ 2 := by
      have h1 := relIndex_mul_card F Q
      rw [inf_eq_left.mpr hFQ, hrel, hcard] at h1
      omega
    have hFc : IsMulCommutative F := IsPGroup.isMulCommutative_of_card_eq_prime_sq hF
    obtain ⟨g, hgF, hgZ⟩ : ∃ g ∈ F, g ∉ Q ⊓ centralizer (Q : Set G) := by
      by_contra hall
      push Not at hall
      have h1 := card_le_of_le (show F ≤ Q ⊓ centralizer (Q : Set G) from hall)
      rw [hF, hZ'] at h1
      omega
    obtain ⟨i, j, c, hi, hj, -, rfl⟩ := mem_closure_normalForm (by decide) hx hy hzx hzy (hFQ hgF)
    obtain ⟨d, hd⟩ := conj_form hx hzx hzy hhx hhy hhz i j c
    have h1 : x ^ (3 * j) * y ^ i * ⁅x, y⁆ ^ d ∈ F := hd ▸ (mem_normalizer_iff.mp hn _).mp hgF
    have h2 := congrArg Subtype.val (hFc.is_comm.comm ⟨_, hgF⟩ ⟨_, h1⟩)
    change x ^ i * y ^ j * ⁅x, y⁆ ^ c * (x ^ (3 * j) * y ^ i * ⁅x, y⁆ ^ d) =
      x ^ (3 * j) * y ^ i * ⁅x, y⁆ ^ d * (x ^ i * y ^ j * ⁅x, y⁆ ^ c) at h2
    rw [mul_form hx hzx hzy, mul_form hx hzx hzy, add_comm (3 * j) i, add_comm i j] at h2
    have h3 := pow_inj_mod.mp (mul_left_cancel h2)
    rw [hoz] at h3
    have h4 : ∀ i < 5, ∀ j < 5, (4 * (3 * j) * j) % 5 = (4 * i * i) % 5 → i = 0 ∧ j = 0 := by decide
    obtain ⟨rfl, rfl⟩ := h4 i hi j hj (by omega)
    exact hgZ (by simpa using pow_mem hzZ c)

end SymmetricSubgroupAsymptotics.NonresidueLineFloor
