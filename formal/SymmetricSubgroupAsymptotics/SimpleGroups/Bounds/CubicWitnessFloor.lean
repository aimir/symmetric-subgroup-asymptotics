import SymmetricSubgroupAsymptotics.SimpleGroups.CoprimeExtraspecialFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.ExtraspecialFloor
import CFSG.LocalAnalysis.SectionRank.Sporadic.LocalWitness

/-! Index bounds from two generators `x`, `y` of a nonabelian group of order `p ^ 3`. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.CubicWitnessFloor
open Subgroup SimpleIndexFloor CFSG.SectionRank.LocalWitness
open scoped commutatorElement

theorem cube_structure {Q : Type*} [Group Q] {p : ℕ} (hp : p.Prime) (hcard : Nat.card Q = p ^ 3)
    (hab : ∃ a b : Q, a * b ≠ b * a) :
    Nat.card (center Q) = p ∧ ∀ a b : Q, a * b * a⁻¹ * b⁻¹ ∈ center Q := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite Q := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  have hQp : IsPGroup p Q := IsPGroup.of_card hcard
  obtain ⟨a, b, hab⟩ := hab
  obtain ⟨k, hk, hZ⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ card_subgroup_dvd_card (center Q))
  have hi := (center Q).card_mul_index
  have hk0 : k ≠ 0 := by
    rintro rfl
    have : Nontrivial Q := ⟨a, b, fun h => hab (by rw [h])⟩
    have h2 := Finite.one_lt_card_iff_nontrivial.mpr hQp.center_nontrivial
    rw [hZ, pow_zero] at h2
    exact absurd h2 (lt_irrefl _)
  have hk3 : k ≠ 3 := by
    rintro rfl
    have h1 : center Q = ⊤ := eq_top_of_card_eq _ (by rw [hZ, hcard])
    exact hab (mem_center_iff.mp (h1 ▸ mem_top a) b).symm
  have hk2 : k ≠ 2 := by
    rintro rfl
    rw [hZ, hcard, pow_succ p 2] at hi
    have h2 : Nat.card (Q ⧸ center Q) = p := by
      rw [← index_eq_card]
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hi
    have h3 : IsCyclic (Q ⧸ center Q) := isCyclic_of_prime_card h2
    have h4 := MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center (QuotientGroup.mk' (center Q))
      (by rw [QuotientGroup.ker_mk'])
    exact hab (h4.is_comm.comm a b)
  have hk1 : k = 1 := by omega
  subst hk1
  rw [pow_one] at hZ
  refine ⟨hZ, fun c d => ?_⟩
  rw [hZ, hcard, show p ^ 3 = p * p ^ 2 by ring] at hi
  have h2 : Nat.card (Q ⧸ center Q) = p ^ 2 := by
    rw [← index_eq_card]
    exact Nat.eq_of_mul_eq_mul_left hp.pos hi
  have h3 : IsMulCommutative (Q ⧸ center Q) := IsPGroup.isMulCommutative_of_card_eq_prime_sq h2
  rw [← QuotientGroup.eq_one_iff]
  have h4 := h3.is_comm.comm (c : Q ⧸ center Q) (d : Q ⧸ center Q)
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [h4, mul_inv_cancel_right, mul_inv_cancel]

theorem floor {G : Type} [Group G] [Finite G] [IsSimpleGroup G] {p : ℕ} (hp : p.Prime) {x y : G} (hz : ⁅x, y⁆ ≠ 1)
    (hcard : Nat.card (closure ({x, y} : Set G)) = p ^ 3) : Floor G (p ^ 2) := by
  let Q := closure ({x, y} : Set G)
  have hxQ : x ∈ Q := subset_closure (by simp)
  have hyQ : y ∈ Q := subset_closure (by simp)
  obtain ⟨hZ, hder⟩ := cube_structure (Q := Q) hp hcard
    ⟨⟨x, hxQ⟩, ⟨y, hyQ⟩, fun h => hz (commutatorElement_eq_one_iff_mul_comm.mpr (congrArg Subtype.val h))⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial (center Q) := Finite.one_lt_card_iff_nontrivial.mp (by rw [hZ]; exact hp.one_lt)
  obtain ⟨u, hu⟩ := exists_ne (1 : center Q)
  have ho' : orderOf (u : Q) = p := by
    rw [orderOf_coe]
    have h1 : orderOf u ∣ p := hZ ▸ orderOf_dvd_natCard u
    exact ((Nat.dvd_prime hp).mp h1).resolve_left fun h => hu (orderOf_eq_one_iff.mp h)
  have hcen : center Q = zpowers (u : Q) := by
    refine (eq_of_le_of_card_ge (zpowers_le.mpr u.2) ?_).symm
    rw [Nat.card_zpowers, ho', hZ]
  exact ExtraspecialFloor.floor (Q := Q) (n := 1) hp ho' hcen (fun a b => hcen ▸ hder a b) hcard Q.subtype Q.subtype_injective

section Action
variable {G : Type*} [Group G] {x y h : G}

private theorem mul_form (hx : x ^ 5 = 1) (hzx : Commute ⁅x, y⁆ x) (hzy : Commute ⁅x, y⁆ y) (i j c i' j' c' : ℕ) :
    ∃ d, x ^ i * y ^ j * ⁅x, y⁆ ^ c * (x ^ i' * y ^ j' * ⁅x, y⁆ ^ c') = x ^ (i + i') * y ^ (j + j') * ⁅x, y⁆ ^ d := by
  have hz5 : ⁅x, y⁆ ^ 5 = 1 := by rw [commutator_pow_eq hzx, hx, commutatorElement_one_left]
  have key : ∀ j, ∃ d, y ^ j * x ^ i' = x ^ i' * y ^ j * ⁅x, y⁆ ^ d := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨d, hd⟩ := ih
      refine ⟨(5 - 1) * i' + d, ?_⟩
      have hc : Commute (⁅x, y⁆ ^ ((5 - 1) * i')) (y ^ j) := (hzy.pow_left _).pow_right _
      calc y ^ (j + 1) * x ^ i' = y * (y ^ j * x ^ i') := by rw [pow_succ', mul_assoc]
        _ = y * x ^ i' * y ^ j * ⁅x, y⁆ ^ d := by rw [hd]; simp only [mul_assoc]
        _ = x ^ i' * y * (⁅x, y⁆ ^ ((5 - 1) * i') * y ^ j) * ⁅x, y⁆ ^ d := by
          rw [y_mul_x_pow (by decide) hzx hzy hz5]; simp only [mul_assoc]
        _ = _ := by rw [hc.eq, pow_succ', pow_add]; simp only [mul_assoc]
  obtain ⟨d, hd⟩ := key j
  refine ⟨d + c + c', ?_⟩
  have h1 : Commute (⁅x, y⁆ ^ c) (x ^ i') := (hzx.pow_left _).pow_right _
  have h2 : Commute (⁅x, y⁆ ^ (d + c)) (y ^ j') := (hzy.pow_left _).pow_right _
  calc x ^ i * y ^ j * ⁅x, y⁆ ^ c * (x ^ i' * y ^ j' * ⁅x, y⁆ ^ c')
      = x ^ i * y ^ j * (⁅x, y⁆ ^ c * x ^ i') * y ^ j' * ⁅x, y⁆ ^ c' := by simp only [mul_assoc]
    _ = x ^ i * (y ^ j * x ^ i') * ⁅x, y⁆ ^ c * y ^ j' * ⁅x, y⁆ ^ c' := by rw [h1.eq]; simp only [mul_assoc]
    _ = x ^ i * x ^ i' * y ^ j * (⁅x, y⁆ ^ (d + c) * y ^ j') * ⁅x, y⁆ ^ c' := by
      rw [hd, pow_add ⁅x, y⁆ d c]; simp only [mul_assoc]
    _ = _ := by rw [h2.eq, pow_add x, pow_add y, pow_add ⁅x, y⁆ (d + c) c']; simp only [mul_assoc]

private theorem pow_form (hx : x ^ 5 = 1) (hzx : Commute ⁅x, y⁆ x) (hzy : Commute ⁅x, y⁆ y) (i j c n : ℕ) :
    ∃ d, (x ^ i * y ^ j * ⁅x, y⁆ ^ c) ^ n = x ^ (n * i) * y ^ (n * j) * ⁅x, y⁆ ^ d := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨d', hd'⟩ := mul_form hx hzx hzy (n * i) (n * j) d i j c
    exact ⟨d', by rw [pow_succ, hd, hd', Nat.succ_mul, Nat.succ_mul]⟩

/-- The exponents of `h ^ k * x * h ^ (-k)` modulo the centre. -/
def exps : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 => ((exps k).1 + 2 * (exps k).2, 2 * (exps k).1 + 2 * (exps k).2)

private theorem conj_pow_form (hx : x ^ 5 = 1) (hzx : Commute ⁅x, y⁆ x) (hzy : Commute ⁅x, y⁆ y)
    (hhx : h * x * h⁻¹ = x ^ 1 * y ^ 2 * ⁅x, y⁆ ^ 2) (hhy : h * y * h⁻¹ = x ^ 2 * y ^ 2 * ⁅x, y⁆ ^ 4)
    (hhz : h * ⁅x, y⁆ * h⁻¹ = ⁅x, y⁆ ^ 3) (k : ℕ) :
    ∃ d, h ^ k * x * (h ^ k)⁻¹ = x ^ (exps k).1 * y ^ (exps k).2 * ⁅x, y⁆ ^ d := by
  induction k with
  | zero => exact ⟨0, by simp [exps]⟩
  | succ k ih =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨d1, h1⟩ := pow_form hx hzx hzy 1 2 2 (exps k).1
    obtain ⟨d2, h2⟩ := pow_form hx hzx hzy 2 2 4 (exps k).2
    obtain ⟨d3, h3⟩ := mul_form hx hzx hzy ((exps k).1 * 1) ((exps k).1 * 2) d1 ((exps k).2 * 2) ((exps k).2 * 2) d2
    refine ⟨d3 + 3 * d, ?_⟩
    calc h ^ (k + 1) * x * (h ^ (k + 1))⁻¹ = h * (h ^ k * x * (h ^ k)⁻¹) * h⁻¹ := by
          rw [pow_succ', mul_inv_rev]; simp only [mul_assoc]
      _ = (h * x * h⁻¹) ^ (exps k).1 * (h * y * h⁻¹) ^ (exps k).2 * (h * ⁅x, y⁆ * h⁻¹) ^ d := by
          rw [hd, conj_pow, conj_pow, conj_pow]; group
      _ = x ^ (exps (k + 1)).1 * y ^ (exps (k + 1)).2 * ⁅x, y⁆ ^ (d3 + 3 * d) := by
          have e1 : (exps k).1 * 1 + (exps k).2 * 2 = (exps (k + 1)).1 := by change _ = (exps k).1 + 2 * (exps k).2; omega
          have e2 : (exps k).1 * 2 + (exps k).2 * 2 = (exps (k + 1)).2 := by change _ = 2 * (exps k).1 + 2 * (exps k).2; omega
          rw [hhx, hhy, hhz, h1, h2, h3, e1, e2, ← pow_mul, pow_add ⁅x, y⁆ d3, ← mul_assoc]

private def step (v : Fin 5 × Fin 5) : Fin 5 × Fin 5 := (v.1 + 2 * v.2, 2 * v.1 + 2 * v.2)

private theorem exps_step (k : ℕ) :
    (exps k).1 % 5 = ((step^[k] (1, 0)).1 : ℕ) ∧ (exps k).2 % 5 = ((step^[k] (1, 0)).2 : ℕ) := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize step^[k] (1, 0) = v at ih ⊢
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := v
    simp only at ih
    constructor
    · change ((exps k).1 + 2 * (exps k).2) % 5 = (a + (2 * b) % 5) % 5
      omega
    · change (2 * (exps k).1 + 2 * (exps k).2) % 5 = ((2 * a) % 5 + (2 * b) % 5) % 5
      omega

private theorem three_dvd (k : ℕ) (h1 : (exps k).1 % 5 = 1) (h2 : (exps k).2 % 5 = 0) : 3 ∣ k := by
  obtain ⟨h3, h4⟩ := exps_step k
  have hper : Function.IsPeriodicPt step 24 (1, 0) := by decide
  rw [h1] at h3
  rw [h2] at h4
  have h5 : step^[k % 24] (1, 0) = (1, 0) := by
    rw [hper.iterate_mod_apply]
    exact Prod.ext (Fin.ext h3.symm) (Fin.ext h4.symm)
  have h6 : ∀ j < 24, step^[j] (1, 0) = (1, 0) → 3 ∣ j := by decide
  have h7 := h6 _ (Nat.mod_lt k (by decide)) h5
  omega

end Action

/-- `5^(1+2)` with an element that acts on the quotient by the centre with order 24. -/
theorem floor_seventyFive {G : Type} [Group G] [Finite G] [IsSimpleGroup G] {x y h : G} (hx : x ^ 5 = 1) (hy : y ^ 5 = 1)
    (hz : ⁅x, y⁆ ≠ 1) (hzx : Commute ⁅x, y⁆ x) (hzy : Commute ⁅x, y⁆ y)
    (hcard : Nat.card (closure ({x, y} : Set G)) = 5 ^ 3)
    (hhx : h * x * h⁻¹ = x ^ 1 * y ^ 2 * ⁅x, y⁆ ^ 2) (hhy : h * y * h⁻¹ = x ^ 2 * y ^ 2 * ⁅x, y⁆ ^ 4)
    (hhz : h * ⁅x, y⁆ * h⁻¹ = ⁅x, y⁆ ^ 3) : Floor G 75 := by
  let Q := closure ({x, y} : Set G)
  have hxQ : x ∈ Q := subset_closure (by simp)
  have hyQ : y ∈ Q := subset_closure (by simp)
  have hzQ : ⁅x, y⁆ ∈ Q := by
    rw [commutatorElement_def]
    exact Q.mul_mem (Q.mul_mem (Q.mul_mem hxQ hyQ) (Q.inv_mem hxQ)) (Q.inv_mem hyQ)
  have hhQ : h ∈ normalizer (Q : Set G) := by
    have h1 : Q.map (MulAut.conj h).toMonoidHom ≤ Q := by
      rw [MonoidHom.map_closure, closure_le]
      rintro _ ⟨g, hg, rfl⟩
      rcases hg with rfl | rfl
      · change h * g * h⁻¹ ∈ Q
        rw [hhx]
        exact Q.mul_mem (Q.mul_mem (Q.pow_mem hxQ _) (Q.pow_mem hyQ _)) (Q.pow_mem hzQ _)
      · change h * g * h⁻¹ ∈ Q
        rw [hhy]
        exact Q.mul_mem (Q.mul_mem (Q.pow_mem hxQ _) (Q.pow_mem hyQ _)) (Q.pow_mem hzQ _)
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
  -- the normal form is unique
  let F : Fin 5 × Fin 5 × Fin 5 → Q := fun t =>
    ⟨x ^ (t.1 : ℕ) * y ^ (t.2.1 : ℕ) * ⁅x, y⁆ ^ (t.2.2 : ℕ),
      Q.mul_mem (Q.mul_mem (Q.pow_mem hxQ _) (Q.pow_mem hyQ _)) (Q.pow_mem hzQ _)⟩
  have hFs : Function.Surjective F := fun g => by
    obtain ⟨i, j, k, hi, hj, hk, hg⟩ := mem_closure_normalForm (by decide) hx hy hzx hzy g.2
    exact ⟨(⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩), Subtype.ext hg.symm⟩
  have hFi : Function.Injective F :=
    (hFs.bijective_of_nat_card_le (by rw [hcard, Nat.card_prod, Nat.card_prod, Nat.card_fin]; decide)).1
  have hz5 : ⁅x, y⁆ ^ 5 = 1 := by rw [commutator_pow_eq hzx, hx, commutatorElement_one_left]
  have huniq : ∀ i j d : ℕ, x = x ^ i * y ^ j * ⁅x, y⁆ ^ d → i % 5 = 1 ∧ j % 5 = 0 := by
    intro i j d hh
    have h1 : F (⟨i % 5, Nat.mod_lt _ (by decide)⟩, ⟨j % 5, Nat.mod_lt _ (by decide)⟩, ⟨d % 5, Nat.mod_lt _ (by decide)⟩) =
        F (1, 0, 0) := by
      apply Subtype.ext
      change x ^ (i % 5) * y ^ (j % 5) * ⁅x, y⁆ ^ (d % 5) = x ^ 1 * y ^ 0 * ⁅x, y⁆ ^ 0
      rw [← pow_eq_pow_mod _ hx, ← pow_eq_pow_mod _ hy, ← pow_eq_pow_mod _ hz5, ← hh]
      simp
    have h2 := hFi h1
    exact ⟨congrArg (fun t => (t.1 : ℕ)) h2, congrArg (fun t => (t.2.1 : ℕ)) h2⟩
  obtain ⟨k, m, hm, ho⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos h).ne' 3 (by decide)
  refine CoprimeExtraspecialFloor.floor Q (t := h ^ m) (p := 5) (n := 1) (r := 3) (k := k) Nat.prime_five Nat.prime_three
    (by decide) CoprimeExtraspecialFloor.order_five_three ?_ hcard (pow_mem hhQ m) ⟨x, hxQ, fun hc => hm ?_⟩
    ⟨x, hxQ, y, hyQ, fun hc => hz (commutatorElement_eq_one_iff_mul_comm.mpr hc)⟩ (by decide) (by decide)
  · rw [← pow_mul, mul_comm, ← ho, pow_orderOf_eq_one]
  · obtain ⟨d, hd⟩ := conj_pow_form hx hzx hzy hhx hhy hhz m
    rw [← hc, mul_inv_cancel_right] at hd
    obtain ⟨h1, h2⟩ := huniq _ _ _ hd
    exact three_dvd m h1 h2

end SymmetricSubgroupAsymptotics.CubicWitnessFloor
