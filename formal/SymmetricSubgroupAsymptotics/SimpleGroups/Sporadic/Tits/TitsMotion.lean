import SymmetricSubgroupAsymptotics.SimpleGroups.ElementaryMotion
import Mathlib.GroupTheory.PGroup

/-! A simple group of order 17971200 whose elements `t, e, f, h, k` satisfy the relations below has no proper subgroup of index
below 38. (The Tits group contains such elements.)

`z = [f, t e t⁻¹]` is an involution, the conjugates of `e` under `t` generate an elementary abelian group of order 16, and
`ElementaryMotion` shows that `z` moves at least 32 points. The conjugates of `t` fill the group `⟨t, k t k⁻¹⟩` of order 25.
By Burnside's lemma `t` fixes `n - 25` of `n < 50` points. If `32 ≤ n ≤ 36`, then `t` fixes the at most four fixed points of `z`,
and the number of other fixed points of `t` is even. This gives `n - 25 ≡ n` modulo 2. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.TitsMotion
open MulAction

structure Data {S : Type*} [Group S] (t e f h k z : S) : Prop where
  t5 : t ^ 5 = 1
  t1 : t ≠ 1
  e2 : e * e = 1
  ee1 : e * (t * e * t⁻¹) = (t * e * t⁻¹) * e
  ee2 : e * (t ^ 2 * e * (t ^ 2)⁻¹) = (t ^ 2 * e * (t ^ 2)⁻¹) * e
  z2 : z * z = 1
  z1 : z ≠ 1
  zt : z * t = t * z
  ze : z * e = e * z
  zf : z * f = f * z
  f0 : f * e = e * f
  f1 : f * (t * e * t⁻¹) = (t * e * t⁻¹) * z * f
  f2 : f * (t ^ 2 * e * (t ^ 2)⁻¹) = (t ^ 2 * e * (t ^ 2)⁻¹) * f
  f3 : f * (t ^ 3 * e * (t ^ 3)⁻¹) = (t ^ 3 * e * (t ^ 3)⁻¹) * f
  f4 : f * (t ^ 4 * e * (t ^ 4)⁻¹) = (t ^ 4 * e * (t ^ 4)⁻¹) * z * f
  st : (k * t * k⁻¹) * t = t * (k * t * k⁻¹)
  ks : k * (k * t * k⁻¹) * k⁻¹ = t ^ 4 * (k * t * k⁻¹) ^ 4
  ht : h * t * h⁻¹ = t ^ 2
  hs : h * (k * t * k⁻¹) * h⁻¹ = t ^ 4 * (k * t * k⁻¹) ^ 3

namespace Data
variable {S : Type*} [Group S] {t e f h k z : S} (D : Data t e f h k z)
include D

theorem pow_mod (a : ℕ) : t ^ a = t ^ (a % 5) := by
  conv_lhs => rw [← Nat.div_add_mod a 5, pow_add, pow_mul, D.t5, one_pow, one_mul]

theorem tz (a : ℕ) : t ^ a * z = z * t ^ a := ((show Commute z t from D.zt).pow_right a).eq.symm

/-- The conjugates of `e`. -/
theorem conj_conj (a b : ℕ) : t ^ a * (t ^ b * e * (t ^ b)⁻¹) * (t ^ a)⁻¹ = t ^ (a + b) * e * (t ^ (a + b))⁻¹ := by
  rw [pow_add]; group

theorem commute_gen (b : ℕ) (hb : b < 5) : Commute e (t ^ b * e * (t ^ b)⁻¹) := by
  have h3 : ∀ a b : ℕ, (a + b) % 5 = 0 → Commute e (t ^ a * e * (t ^ a)⁻¹) → Commute e (t ^ b * e * (t ^ b)⁻¹) := by
    intro a b hab hc
    have h1 := hc.map (MulAut.conj (t ^ b))
    simp only [MulAut.conj_apply] at h1
    rw [D.conj_conj, D.pow_mod (b + a), Nat.add_comm b a, hab, pow_zero, one_mul, inv_one, mul_one] at h1
    exact h1.symm
  interval_cases b
  · simp
  · simpa using (show Commute e (t * e * t⁻¹) from D.ee1)
  · exact D.ee2
  · exact h3 2 3 rfl D.ee2
  · exact h3 1 4 rfl (by simpa using (show Commute e (t * e * t⁻¹) from D.ee1))

theorem commute_all (a b : ℕ) : (t ^ a * e * (t ^ a)⁻¹) * (t ^ b * e * (t ^ b)⁻¹) = (t ^ b * e * (t ^ b)⁻¹) * (t ^ a * e * (t ^ a)⁻¹) := by
  have h1 := (D.commute_gen ((b + 4 * a) % 5) (Nat.mod_lt _ (by decide))).map (MulAut.conj (t ^ a))
  simp only [MulAut.conj_apply] at h1
  rw [D.conj_conj, D.pow_mod (a + (b + 4 * a) % 5), show (a + (b + 4 * a) % 5) % 5 = b % 5 by omega, ← D.pow_mod b] at h1
  exact h1

/-- `f` multiplies the conjugates of `e` by `1, z, 1, 1, z`. -/
theorem f_conj (b : ℕ) (hb : b < 5) : f * (t ^ b * e * (t ^ b)⁻¹) * f⁻¹ =
    (t ^ b * e * (t ^ b)⁻¹) * z ^ ((![0, 1, 0, 0, 1] : Fin 5 → ZMod 2) ⟨b, hb⟩).val := by
  rw [mul_inv_eq_iff_eq_mul]
  interval_cases b
  · simpa using D.f0
  · have : ((![0, 1, 0, 0, 1] : Fin 5 → ZMod 2) ⟨1, hb⟩).val = 1 := rfl
    rw [this, pow_one, pow_one]
    exact D.f1
  · simpa using D.f2
  · simpa using D.f3
  · have : ((![0, 1, 0, 0, 1] : Fin 5 → ZMod 2) ⟨4, hb⟩).val = 1 := rfl
    rw [this, pow_one]
    exact D.f4

theorem thirtyTwo_le {X : Type*} [MulAction S X] [Finite X] {x : X} (hx : z • x ≠ x) :
    32 ≤ Nat.card {y : X // z • y ≠ y} := by
  refine ElementaryMotion.le_card_moved (n := 4) (m := 5) D.z2 (fun i => t ^ (i : ℕ) * e * (t ^ (i : ℕ))⁻¹) (fun i => ?_)
    (fun i j => D.commute_all i j) (fun i => ?_) (fun j => t ^ (j : ℕ) * f * (t ^ (j : ℕ))⁻¹) (fun j => ?_)
    (fun j i => (![0, 1, 0, 0, 1] : Fin 5 → ZMod 2) ⟨((i : ℕ) + 4 * j) % 5, Nat.mod_lt _ (by decide)⟩) (fun j i => ?_)
    (by decide +kernel) hx
  · rw [show t ^ (i : ℕ) * e * (t ^ (i : ℕ))⁻¹ * (t ^ (i : ℕ) * e * (t ^ (i : ℕ))⁻¹) = t ^ (i : ℕ) * (e * e) * (t ^ (i : ℕ))⁻¹ by group,
      D.e2, mul_one, mul_inv_cancel]
  · have h1 : Commute z (t ^ (i : ℕ)) := (show Commute z t from D.zt).pow_right _
    exact (((h1.mul_right (show Commute z e from D.ze)).mul_right h1.inv_right).eq).symm
  · have h1 : Commute z (t ^ (j : ℕ)) := (show Commute z t from D.zt).pow_right _
    exact (((h1.mul_right (show Commute z f from D.zf)).mul_right h1.inv_right).eq).symm
  · have h1 := D.f_conj (((i : ℕ) + 4 * j) % 5) (Nat.mod_lt _ (by decide))
    have h2 := congrArg (fun a => t ^ (j : ℕ) * a * (t ^ (j : ℕ))⁻¹) h1
    set n := ((![0, 1, 0, 0, 1] : Fin 5 → ZMod 2) ⟨((i : ℕ) + 4 * j) % 5, Nat.mod_lt _ (by decide)⟩).val
    have h3 : t ^ (j : ℕ) * (t ^ (((i : ℕ) + 4 * j) % 5) * e * (t ^ (((i : ℕ) + 4 * j) % 5))⁻¹) * (t ^ (j : ℕ))⁻¹ =
        t ^ (i : ℕ) * e * (t ^ (i : ℕ))⁻¹ := by
      rw [D.conj_conj, D.pow_mod, show ((j : ℕ) + ((i : ℕ) + 4 * j) % 5) % 5 = i % 5 by omega, ← D.pow_mod]
    have h4 : Commute (z ^ n) (t ^ (j : ℕ)) := ((show Commute z t from D.zt).pow_pow _ _)
    calc t ^ (j : ℕ) * f * (t ^ (j : ℕ))⁻¹ * (t ^ (i : ℕ) * e * (t ^ (i : ℕ))⁻¹) * (t ^ (j : ℕ) * f * (t ^ (j : ℕ))⁻¹)⁻¹
        = t ^ (j : ℕ) * (f * (t ^ (((i : ℕ) + 4 * j) % 5) * e * (t ^ (((i : ℕ) + 4 * j) % 5))⁻¹) * f⁻¹) * (t ^ (j : ℕ))⁻¹ := by
          rw [← h3]; group
      _ = _ := h2
      _ = (t ^ (j : ℕ) * (t ^ (((i : ℕ) + 4 * j) % 5) * e * (t ^ (((i : ℕ) + 4 * j) % 5))⁻¹) * (t ^ (j : ℕ))⁻¹) * z ^ n := by
          have h5 : z ^ n * (t ^ (j : ℕ))⁻¹ = (t ^ (j : ℕ))⁻¹ * z ^ n := h4.inv_right.eq
          rw [← mul_assoc, mul_assoc _ (z ^ n), h5]; group
      _ = _ := by rw [h3]

/-! ### The fixed points of `t` -/

/-- `t ^ i * s ^ j`. -/
def el (t k : S) (p : ZMod 5 × ZMod 5) : S := t ^ p.1.val * (k * t * k⁻¹) ^ p.2.val

theorem s5 : (k * t * k⁻¹) ^ 5 = 1 := by rw [conj_pow, D.t5, mul_one, mul_inv_cancel]

theorem s_mod (a : ℕ) : (k * t * k⁻¹) ^ a = (k * t * k⁻¹) ^ (a % 5) := by
  conv_lhs => rw [← Nat.div_add_mod a 5, pow_add, pow_mul, D.s5, one_pow, one_mul]

theorem el_cast (a b : ℕ) : el t k ((a : ZMod 5), (b : ZMod 5)) = t ^ a * (k * t * k⁻¹) ^ b := by
  change t ^ ((a : ZMod 5)).val * _ ^ ((b : ZMod 5)).val = _
  rw [ZMod.val_natCast, ZMod.val_natCast, ← D.pow_mod, ← D.s_mod]

theorem ts (a b : ℕ) : Commute (t ^ a) ((k * t * k⁻¹) ^ b) := (show Commute t (k * t * k⁻¹) from D.st.symm).pow_pow a b

theorem el_mul (p q : ZMod 5 × ZMod 5) : el t k (p + q) = el t k p * el t k q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  have h1 := D.el_cast (a.val + c.val) (b.val + d.val)
  simp only [Nat.cast_add, ZMod.natCast_val, ZMod.cast_id', id_eq] at h1
  rw [Prod.mk_add_mk, h1, pow_add, pow_add]
  change _ = t ^ a.val * (k * t * k⁻¹) ^ b.val * (t ^ c.val * (k * t * k⁻¹) ^ d.val)
  exact (D.ts c.val b.val).mul_mul_mul_comm _ _

theorem el_zero : el t k 0 = 1 := by
  change t ^ 0 * _ ^ 0 = 1
  rw [pow_zero, pow_zero, one_mul]

theorem k_conj (p : ZMod 5 × ZMod 5) : k * el t k p * k⁻¹ = el t k (4 * p.2, p.1 + 4 * p.2) := by
  have h1 := D.el_cast (4 * p.2.val) (p.1.val + 4 * p.2.val)
  simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_val, ZMod.cast_id', id_eq] at h1
  rw [show ((4 * p.2, p.1 + 4 * p.2) : ZMod 5 × ZMod 5) = (((4 : ℕ) : ZMod 5) * p.2, p.1 + ((4 : ℕ) : ZMod 5) * p.2) from rfl, h1]
  change k * (t ^ p.1.val * (k * t * k⁻¹) ^ p.2.val) * k⁻¹ = _
  rw [show k * (t ^ p.1.val * (k * t * k⁻¹) ^ p.2.val) * k⁻¹ = (k * t ^ p.1.val * k⁻¹) * (k * (k * t * k⁻¹) ^ p.2.val * k⁻¹) by group,
    ← conj_pow (a := k) (b := t), ← conj_pow (a := k) (b := k * t * k⁻¹), D.ks, (D.ts 4 4).mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc,
    (D.ts (4 * p.2.val) p.1.val).eq.symm, mul_assoc, ← pow_add]

theorem h_conj (p : ZMod 5 × ZMod 5) : h * el t k p * h⁻¹ = el t k (2 * p.1 + 4 * p.2, 3 * p.2) := by
  have h1 := D.el_cast (2 * p.1.val + 4 * p.2.val) (3 * p.2.val)
  simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_val, ZMod.cast_id', id_eq] at h1
  rw [show ((2 * p.1 + 4 * p.2, 3 * p.2) : ZMod 5 × ZMod 5) =
    (((2 : ℕ) : ZMod 5) * p.1 + ((4 : ℕ) : ZMod 5) * p.2, ((3 : ℕ) : ZMod 5) * p.2) from rfl, h1]
  change h * (t ^ p.1.val * (k * t * k⁻¹) ^ p.2.val) * h⁻¹ = _
  rw [show h * (t ^ p.1.val * (k * t * k⁻¹) ^ p.2.val) * h⁻¹ = (h * t ^ p.1.val * h⁻¹) * (h * (k * t * k⁻¹) ^ p.2.val * h⁻¹) by group,
    ← conj_pow (a := h) (b := t), ← conj_pow (a := h) (b := k * t * k⁻¹), D.ht, D.hs, (D.ts 4 3).mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc,
    ← pow_add]

section Action
variable {X : Type*} [MulAction S X] [Finite X]

omit [Finite X] in
theorem fix_of_pow {m : ℕ} (hm : m % 5 ≠ 0) {x : X} (hx : t ^ m • x = x) : t • x = x := by
  obtain ⟨n, -, hn⟩ := (by decide : ∀ m < 5, m ≠ 0 → ∃ n < 5, (m * n) % 5 = 1) (m % 5) (Nat.mod_lt _ (by decide)) hm
  have h2 : (t ^ m) ^ n = t := by rw [← pow_mul, D.pow_mod, ← Nat.mod_mul_mod, hn, pow_one]
  have h3 := (stabilizer S x).pow_mem (show t ^ m ∈ stabilizer S x from hx) n
  rw [h2] at h3
  exact h3

omit D [Finite X] in
theorem card_fixedBy_conj (g a : S) : Nat.card (fixedBy X (g * a * g⁻¹)) = Nat.card (fixedBy X a) := by
  rw [← smul_fixedBy, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_smul_set]

theorem card_fixedBy_t {m : ZMod 5} (hm : m ≠ 0) : Nat.card (fixedBy X (el t k (m, 0))) = Nat.card (fixedBy X t) := by
  have h1 : el t k (m, 0) = t ^ m.val := by change t ^ m.val * _ ^ 0 = _; rw [pow_zero, mul_one]
  rw [h1]
  congr 2
  refine Set.Subset.antisymm ?_ (fun x hx => ?_)
  · intro x hx
    refine D.fix_of_pow (m := m.val) ?_ hx
    rw [Nat.mod_eq_of_lt (ZMod.val_lt m)]
    exact fun h => hm ((ZMod.val_eq_zero m).mp h)
  · have h4 : t ∈ stabilizer S x := hx
    exact (stabilizer S x).pow_mem h4 _

/-- All nontrivial elements of `⟨t, s⟩` have the same number of fixed points. -/
theorem card_fixedBy_el {p : ZMod 5 × ZMod 5} (hp : p ≠ 0) : Nat.card (fixedBy X (el t k p)) = Nat.card (fixedBy X t) := by
  let K : ZMod 5 × ZMod 5 → ZMod 5 × ZMod 5 := fun p => (4 * p.2, p.1 + 4 * p.2)
  let H : ZMod 5 × ZMod 5 → ZMod 5 × ZMod 5 := fun p => (2 * p.1 + 4 * p.2, 3 * p.2)
  have hK : ∀ p, Nat.card (fixedBy X (el t k (K p))) = Nat.card (fixedBy X (el t k p)) := fun p => by
    rw [← D.k_conj, card_fixedBy_conj]
  have hH : ∀ p, Nat.card (fixedBy X (el t k (H p))) = Nat.card (fixedBy X (el t k p)) := fun p => by
    rw [← D.h_conj, card_fixedBy_conj]
  have key : ∀ p : ZMod 5 × ZMod 5, p ≠ 0 → ∃ m : ZMod 5, m ≠ 0 ∧ (p = (m, 0) ∨ p = K (m, 0) ∨ p = K (K (m, 0)) ∨
      p = H (K (m, 0)) ∨ p = K (H (K (m, 0))) ∨ p = K (K (H (K (m, 0))))) := by decide +kernel
  obtain ⟨m, hm, h1 | h1 | h1 | h1 | h1 | h1⟩ := key p hp <;> rw [h1] <;> (try simp only [hK, hH]) <;> exact D.card_fixedBy_t hm

theorem burnside : 25 ∣ Nat.card X + 24 * Nat.card (fixedBy X t) := by
  classical
  let ρ : Multiplicative (ZMod 5 × ZMod 5) →* S :=
    { toFun := fun p => el t k (Multiplicative.toAdd p)
      map_one' := D.el_zero
      map_mul' := fun p q => D.el_mul _ _ }
  letI : MulAction (Multiplicative (ZMod 5 × ZMod 5)) X := MulAction.compHom X ρ
  letI := Fintype.ofFinite X
  letI : Fintype (Quotient (orbitRel (Multiplicative (ZMod 5 × ZMod 5)) X)) := Fintype.ofFinite _
  have h1 := sum_card_fixedBy_eq_card_orbits_mul_card_group (Multiplicative (ZMod 5 × ZMod 5)) X
  have h2 : ∀ p : Multiplicative (ZMod 5 × ZMod 5), Fintype.card (fixedBy X p) =
      if p = 1 then Nat.card X else Nat.card (fixedBy X t) := by
    intro p
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (fixedBy X (el t k (Multiplicative.toAdd p))) = _
    split_ifs with hp
    · rw [hp, toAdd_one, D.el_zero]
      have : fixedBy X (1 : S) = Set.univ := Set.eq_univ_of_forall fun x => one_smul S x
      rw [this, Nat.card_univ]
    · exact D.card_fixedBy_el fun h => hp h
  have hc : Fintype.card (Multiplicative (ZMod 5 × ZMod 5)) = 25 := rfl
  rw [Finset.sum_congr rfl fun p _ => h2 p, Finset.sum_ite, Finset.sum_const, Finset.sum_const, hc, Finset.filter_eq',
    if_pos (Finset.mem_univ _), Finset.card_singleton, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, hc, one_smul, smul_eq_mul] at h1
  exact ⟨_, h1.trans (Nat.mul_comm _ _)⟩

theorem modEq_two (h4 : Nat.card (fixedBy X z) ≤ 4) : Nat.card X ≡ Nat.card (fixedBy X t) [MOD 2] := by
  classical
  letI := Fintype.ofFinite X
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsub : ∀ x : X, z • x = x → t • x = x := by
    intro x hx
    by_contra hne
    have h1 : ∀ i j : ℕ, i < j → j < 5 → t ^ i • x ≠ t ^ j • x := by
      intro i j hij hj h
      apply hne
      refine D.fix_of_pow (m := j - i) (by omega) ?_
      rw [show j = i + (j - i) by omega, pow_add, mul_smul] at h
      exact (smul_left_cancel _ h).symm
    have h2 : ∀ i : Fin 5, t ^ (i : ℕ) • x ∈ fixedBy X z := fun i => by
      change z • t ^ (i : ℕ) • x = _
      rw [← mul_smul, ← D.tz, mul_smul, hx]
    have h3 : 5 ≤ Nat.card (fixedBy X z) := by
      refine (Nat.card_fin 5).symm.trans_le
        (Nat.card_le_card_of_injective (fun i : Fin 5 => (⟨_, h2 i⟩ : fixedBy X z)) fun i j h => ?_)
      have h' : t ^ (i : ℕ) • x = t ^ (j : ℕ) • x := congrArg Subtype.val h
      rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
      · exact absurd h' (h1 i j hij j.2)
      · exact Fin.ext hij
      · exact absurd h'.symm (h1 j i hij i.2)
    omega
  let f : Function.End X := fun x => z • x
  have hf : f ^ 2 ^ 1 = 1 := by
    funext x
    change z • z • x = x
    rw [← mul_smul, D.z2, one_smul]
  let g : Function.End (fixedBy X t) := fun x => ⟨z • (x : X), by
    change t • z • (x : X) = _
    rw [← mul_smul, ← D.zt, mul_smul, x.2]⟩
  have hg : g ^ 2 ^ 1 = 1 := by
    funext x
    refine Subtype.ext ?_
    change z • z • (x : X) = x
    rw [← mul_smul, D.z2, one_smul]
  have h1 := Equiv.Perm.card_fixedPoints_modEq hf
  have h2 := Equiv.Perm.card_fixedPoints_modEq hg
  have h3 : Fintype.card (Function.fixedPoints f) = Fintype.card (Function.fixedPoints g) := by
    refine Fintype.card_congr ⟨fun x => ⟨⟨x, hsub x x.2⟩, Subtype.ext x.2⟩, fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩, ?_, ?_⟩
    · intro x; rfl
    · intro x; rfl
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rw [h3] at h1
  exact h1.trans h2.symm

end Action

theorem floor {S : Type} [Group S] [Finite S] [IsSimpleGroup S] {t e f h k z : S} (D : Data t e f h k z)
    (hc : ¬37 ∣ Nat.card S) : SimpleIndexFloor.Floor S 38 := by
  classical
  intro K hK
  have hinj := PrimitiveSocleRawStructure.simple_cosetAction_injective K hK
  have hmove : ∀ a : S, a ≠ 1 → ∃ x : S ⧸ K, a • x ≠ x := by
    intro a ha
    by_contra h
    push Not at h
    exact ha (hinj (Equiv.ext fun x => (h x).trans (one_smul S x).symm))
  obtain ⟨x, hx⟩ := hmove z D.z1
  have h1 := D.thirtyTwo_le hx
  have h2 : Nat.card {y : S ⧸ K // z • y ≠ y} + Nat.card (fixedBy (S ⧸ K) z) = Nat.card (S ⧸ K) := by
    have := Nat.card_congr (Equiv.sumCompl fun y : S ⧸ K => z • y = y)
    rw [Nat.card_sum] at this
    rw [Nat.add_comm]
    exact this
  have h3 := D.burnside (X := S ⧸ K)
  have h4 : Nat.card (fixedBy (S ⧸ K) t) < Nat.card (S ⧸ K) := by
    obtain ⟨y, hy⟩ := hmove t D.t1
    rw [Nat.card_coe_set_eq]
    have h5 : fixedBy (S ⧸ K) t ≠ Set.univ := fun h => hy (show y ∈ fixedBy (S ⧸ K) t by rw [h]; exact Set.mem_univ y)
    exact (Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr h5)).trans_eq (Set.ncard_univ _)
  rw [K.index_eq_card]
  by_contra hlt
  have h37 : Nat.card (S ⧸ K) ≠ 37 := fun h => hc (h ▸ K.index_eq_card ▸ K.index_dvd_card)
  have h5 := D.modEq_two (X := S ⧸ K) (by omega)
  unfold Nat.ModEq at h5
  omega

end Data

end SymmetricSubgroupAsymptotics.TitsMotion
