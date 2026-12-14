import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.ClassNumberCentralizerBound
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.Data.Fintype.CardEmbedding

/-! Centralizers in a multiply transitive group. If `y` has prime order `q` and moves `a`, an element that commutes with `y`
and fixes `a` fixes the points `y ^ i • a`; so a bound for the stabilizer of a few points bounds the centralizer of `y`. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.MultiplyTransitiveCentralizer
open Subgroup MulAction

variable {G X : Type*} [Group G] [Finite G] [MulAction G X]

/-- Every subgroup that fixes `k` distinct points has at most `M` elements. -/
def Small (G X : Type*) [Group G] [MulAction G X] (k M : ℕ) : Prop :=
  ∀ x : Fin k → X, Function.Injective x → ∀ H : Subgroup G, (∀ g ∈ H, ∀ i, g • x i = x i) → Nat.card H ≤ M

theorem Small.succ {k M : ℕ} (h : Small G X k M) : Small G X (k + 1) M := fun x hx H hH =>
  h (fun i => x i.castSucc) (fun _ _ hij => Fin.castSucc_injective k (hx hij)) H fun g hg i => hH g hg i.castSucc

theorem card_le_mul (H : Subgroup G) (x : X) (s : Finset X) (h : ∀ g ∈ H, g • x ∈ s) :
    Nat.card H ≤ s.card * Nat.card (H ⊓ stabilizer G x : Subgroup G) := by
  classical
  have h1 := Nat.card_congr (orbitProdStabilizerEquivGroup H x)
  rw [Nat.card_prod] at h1
  have h2 : Nat.card (orbit H x) ≤ s.card := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ s.finite_toSet
    rintro _ ⟨g, rfl⟩
    exact h g g.2
  have h3 : Nat.card (stabilizer H x) ≤ Nat.card (H ⊓ stabilizer G x : Subgroup G) := by
    refine Nat.card_le_card_of_injective (fun g => ⟨(g : H), g.1.2, g.2⟩) fun g g' hgg => ?_
    exact Subtype.ext (Subtype.ext (congrArg (fun z : (H ⊓ stabilizer G x : Subgroup G) => (z : G)) hgg))
  rw [← h1]
  exact Nat.mul_le_mul h2 h3

/-- The stabilizer of `k` points in a `k`-transitive group. -/
theorem card_stabilizer [Finite X] {k : ℕ} (ht : IsMultiplyPretransitive G X k) (x : Fin k ↪ X) :
    Nat.card (Fin k ↪ X) * Nat.card (stabilizer G x) = Nat.card G := by
  have h1 := Nat.card_congr (orbitProdStabilizerEquivGroup G x)
  rw [Nat.card_prod, orbit_eq_univ G x, Nat.card_univ] at h1
  exact h1

theorem small_of_transitive [Finite X] {k M : ℕ} (ht : IsMultiplyPretransitive G X k)
    (hc : Nat.card G ≤ (Nat.card X).descFactorial k * M) : Small G X k M := by
  classical
  intro x hx H hH
  have : Fintype X := Fintype.ofFinite X
  have h1 := card_stabilizer ht ⟨x, hx⟩
  have h2 : Nat.card (Fin k ↪ X) = (Nat.card X).descFactorial k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin, Nat.card_eq_fintype_card]
  have hpos : 0 < (Nat.card X).descFactorial k := h2 ▸ Nat.card_pos_iff.mpr ⟨⟨⟨x, hx⟩⟩, inferInstance⟩
  rw [h2] at h1
  refine le_trans (card_le_of_le fun g hg => ?_) (Nat.le_of_mul_le_mul_left (h1.trans_le hc) hpos)
  exact Function.Embedding.ext fun i => hH g hg i

/-- One more point: if elements of order three fix `k` given points and between them no other, the bound drops by three. -/
theorem small_succ_of_three [Finite X] {k M : ℕ} (ht : IsMultiplyPretransitive G X k)
    (hc : Nat.card G ≤ (Nat.card X).descFactorial k * (3 * M)) (b : Fin k ↪ X)
    (hd : ∀ p, p ∉ Set.range b → ∃ d : G, d ^ 3 = 1 ∧ (∀ i, d • b i = b i) ∧ d • p ≠ p) : Small G X (k + 1) M := by
  classical
  intro x hx H hH
  let x' : Fin k ↪ X := ⟨fun i => x i.castSucc, fun _ _ hij => Fin.castSucc_injective k (hx hij)⟩
  obtain ⟨g, hg⟩ := ht.exists_smul_eq b x'
  have hgi : ∀ i, g • b i = x i.castSucc := fun i => DFunLike.congr_fun hg i
  have hp : g⁻¹ • x (Fin.last k) ∉ Set.range b := by
    rintro ⟨i, hi⟩
    have h1 : x i.castSucc = x (Fin.last k) := by rw [← hgi, hi, smul_inv_smul]
    exact (Fin.castSucc_lt_last i).ne (hx h1)
  obtain ⟨d, hd3, hdb, hdp⟩ := hd _ hp
  set p := g⁻¹ • x (Fin.last k) with hpdef
  have hS : Nat.card (stabilizer G b) ≤ 3 * M :=
    small_of_transitive ht hc b b.injective _ fun s hs i => DFunLike.congr_fun hs i
  have hdS : d ∈ stabilizer G b := Function.Embedding.ext hdb
  have horb : 3 ≤ Nat.card (orbit (stabilizer G b) p) := by
    let f : Fin 3 → orbit (stabilizer G b) p := fun i => ⟨(d ^ (i : ℕ)) • p, ⟨⟨d, hdS⟩ ^ (i : ℕ), rfl⟩⟩
    have hinj : Function.Injective f := by
      have h2 : d ^ 2 • p ≠ p := by
        intro h
        apply hdp
        calc d • p = d • (d ^ 2 • p) := by rw [h]
          _ = d ^ 3 • p := by rw [← mul_smul, ← pow_succ']
          _ = p := by rw [hd3, one_smul]
      have h3 : d ^ 2 • p ≠ d • p := by
        intro h
        apply hdp
        rw [pow_two, mul_smul] at h
        exact smul_left_cancel d h
      intro i j hij
      have hij' : (d ^ (i : ℕ)) • p = (d ^ (j : ℕ)) • p := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> simp at hij' ⊢ <;>
        first
          | exact hdp hij'
          | exact hdp hij'.symm
          | exact h2 hij'
          | exact h2 hij'.symm
          | exact h3 hij'
          | exact h3 hij'.symm
    have := Nat.card_le_card_of_injective f hinj
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  have hmul := Nat.card_congr (orbitProdStabilizerEquivGroup (stabilizer G b) p)
  rw [Nat.card_prod] at hmul
  have hH' : Nat.card H ≤ Nat.card (stabilizer (stabilizer G b) p) := by
    refine Nat.card_le_card_of_injective (fun h : H => ⟨⟨g⁻¹ * h * g, Function.Embedding.ext fun i => ?_⟩, ?_⟩)
      fun h h' hhh => ?_
    · change (g⁻¹ * (h : G) * g) • b i = b i
      rw [mul_smul, mul_smul, hgi, hH h h.2, ← hgi, inv_smul_smul]
    · change (g⁻¹ * (h : G) * g) • p = p
      rw [hpdef, mul_smul, mul_smul, smul_inv_smul, hH h h.2]
    · have h1 : g⁻¹ * (h : G) * g = g⁻¹ * (h' : G) * g := congrArg (fun z => ((z : stabilizer G b) : G)) (congrArg Subtype.val hhh)
      exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))
  have h3 : 3 * Nat.card (stabilizer (stabilizer G b) p) ≤ 3 * M :=
    (Nat.mul_le_mul_right _ horb).trans (hmul.trans_le hS)
  omega

section Centralizer
variable [FaithfulSMul G X]

theorem smul_eq_of_pow {y : G} {a : X} {q m : ℕ} (hq : q.Prime) (hy : y ^ q = 1) (hm : 0 < m) (hmq : m < q)
    (h : y ^ m • a = a) : y • a = a := by
  have h1 : y ^ m ∈ stabilizer G a := h
  have h2 : y ^ q ∈ stabilizer G a := by rw [hy]; exact one_mem _
  have hg : m.gcd q = 1 := ((hq.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd hm hd) (by omega)).symm)
  have h3 : y ^ (m.gcd q : ℤ) ∈ stabilizer G a := by
    rw [Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    exact mul_mem (zpow_mem h1 _) (zpow_mem h2 _)
  rw [hg, Nat.cast_one, zpow_one] at h3
  exact h3

theorem powers_injective {y : G} {a : X} {q k : ℕ} (hq : q.Prime) (hy : y ^ q = 1) (hk : k ≤ q) (ha : y • a ≠ a) :
    Function.Injective fun i : Fin k => y ^ (i : ℕ) • a := by
  have key : ∀ i j : ℕ, i < j → j < q → y ^ i • a ≠ y ^ j • a := by
    intro i j hij hj h
    apply ha
    refine smul_eq_of_pow hq hy (m := j - i) (by omega) (by omega) (smul_left_cancel (y ^ i) ?_)
    rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' hij.le]
    exact h.symm
  intro i j hij
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with h | h | h
  · exact absurd hij (key _ _ h (by omega))
  · exact Fin.ext h
  · exact absurd hij.symm (key _ _ h (by omega))

theorem pow_smul_fixed {g y : G} {a : X} (hg : g * y = y * g) (ha : g • a = a) (i : ℕ) : g • y ^ i • a = y ^ i • a := by
  rw [← mul_smul, ((show Commute g y from hg).pow_right i).eq, mul_smul, ha]

theorem exists_moved {y : G} (hy : y ≠ 1) : ∃ a : X, y • a ≠ a := by
  by_contra h
  push Not at h
  exact hy (FaithfulSMul.eq_of_smul_eq_smul fun a => by rw [h a, one_smul])

theorem card_centralizer_le [Finite X] {k M q : ℕ} (hM : Small G X k M) (hq : q.Prime) (hk : k ≤ q) {y : G} (hy : orderOf y = q) :
    Nat.card (centralizer {y}) ≤ Nat.card X * M := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have hyq : y ^ q = 1 := hy ▸ pow_orderOf_eq_one y
  have hy1 : y ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hy
    exact hq.one_lt.ne hy
  obtain ⟨a, ha⟩ := exists_moved (X := X) hy1
  refine (card_le_mul (centralizer {y}) a Finset.univ fun _ _ => Finset.mem_univ _).trans ?_
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  refine Nat.mul_le_mul_left _ (hM _ (powers_injective hq hyq hk ha) _ fun g hg i => ?_)
  exact pow_smul_fixed (mem_centralizer_singleton_iff.mp hg.1) hg.2 i

/-- Elements of order three that move at least six points. -/
theorem card_centralizer_le_three [Finite X] {M : ℕ} (hM : Small G X 6 M) {y : G} (hy : y ^ 3 = 1) {a a' : X}
    (ha : y • a ≠ a) (ha' : y • a' ≠ a') (hne : ∀ i < 3, a' ≠ y ^ i • a) :
    Nat.card (centralizer {y}) ≤ Nat.card X * ((Nat.card X - 3) * M) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have hi := powers_injective Nat.prime_three hy le_rfl ha
  have hi' := powers_injective Nat.prime_three hy le_rfl ha'
  let s : Finset X := (Finset.univ.image fun i : Fin 3 => y ^ (i : ℕ) • a)ᶜ
  have hs : s.card = Nat.card X - 3 := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin, Nat.card_eq_fintype_card]
  refine (card_le_mul (centralizer {y}) a Finset.univ fun _ _ => Finset.mem_univ _).trans ?_
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  refine Nat.mul_le_mul_left _ ((card_le_mul _ a' s fun g hg => ?_).trans (hs ▸ Nat.mul_le_mul_left _ ?_))
  · rw [Finset.mem_compl, Finset.mem_image]
    rintro ⟨i, -, h⟩
    refine hne i i.2 (smul_left_cancel g ?_)
    rw [← h, pow_smul_fixed (mem_centralizer_singleton_iff.mp hg.1) hg.2]
  · let x : Fin 6 → X := fun i => if (i : ℕ) < 3 then y ^ (i : ℕ) • a else y ^ ((i : ℕ) - 3) • a'
    have hcross : ∀ i < 3, ∀ j < 3, y ^ i • a ≠ y ^ j • a' := by
      intro i hi3 j hj3 h
      have h1 : a' = y ^ (3 - j + i) • a := by
        rw [pow_add, mul_smul, h, ← mul_smul, ← pow_add, Nat.sub_add_cancel hj3.le, hy, one_smul]
      have h2 : y ^ (3 - j + i) = y ^ ((3 - j + i) % 3) := (pow_mod_orderOf y _).symm.trans (by
        have hd : orderOf y ∣ 3 := orderOf_dvd_of_pow_eq_one hy
        rw [← pow_mod_orderOf y ((3 - j + i) % 3), Nat.mod_mod_of_dvd _ hd])
      exact hne _ (Nat.mod_lt _ (by decide)) (h2 ▸ h1)
    refine hM x ?_ _ fun g hg i => ?_
    · intro i j hij
      simp only [x] at hij
      split_ifs at hij with h1 h2 h2
      · have := congrArg Fin.val (hi (a₁ := ⟨i, h1⟩) (a₂ := ⟨j, h2⟩) hij)
        exact Fin.ext this
      · exact absurd hij (hcross _ h1 _ (by omega))
      · exact absurd hij.symm (hcross _ h2 _ (by omega))
      · have := congrArg Fin.val (hi' (a₁ := ⟨i - 3, by omega⟩) (a₂ := ⟨j - 3, by omega⟩) hij)
        simp only at this
        exact Fin.ext (by omega)
    · have hc := mem_centralizer_singleton_iff.mp hg.1.1
      simp only [x]
      split_ifs
      · exact pow_smul_fixed hc hg.1.2 _
      · exact pow_smul_fixed hc hg.2 _

end Centralizer

end SymmetricSubgroupAsymptotics.MultiplyTransitiveCentralizer
