import SymmetricSubgroupAsymptotics.Primitive.StrongClassBoundInduction
import Mathlib.Data.Sym.Card

/-! Both open cases of the induction follow from one bound for primitive groups. -/
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.StrongClassBoundPrimitiveReduction
open CommutingCosetCount BlockCosetClassBound BlockSystemClassCount SmallDegreeLocalBounds
open StrongClassBoundSteps BinaryBlockNoSwapCount StrongClassBoundInduction

/-- The bound for one primitive group of degree `n ≥ 5` with `k` classes. -/
def Budget (n k : ℕ) : Prop :=
  (n ≤ 8 → 8 * k ^ 3 ≤ 5 ^ n) ∧ (9 ≤ n → (k + 2) ^ 3 * 8 ^ n ≤ 8 * 25 ^ n)

def PrimitiveBudget : Prop :=
  ∀ (G Y : Type) [Group G] [Finite G] [Finite Y] [MulAction G Y] [FaithfulSMul G Y]
    [MulAction.IsPreprimitive G Y], 5 ≤ Nat.card Y → Budget (Nat.card Y) (Nat.card (ConjClasses G))

theorem sixtyfour_mul_le {n : ℕ} (hn : 9 ≤ n) : 64 * 25 ^ n ≤ 40 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ, pow_succ]; omega

theorem ternary_pow_le {n : ℕ} (hn : 7 ≤ n) : 8000 * 27 ^ n ≤ 729 * 40 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ, pow_succ]; omega

theorem strong_of_budget {n k : ℕ} (h : Budget n k) : 8 * k ^ 3 ≤ 5 ^ n := by
  by_cases h8 : n ≤ 8
  · exact h.1 h8
  have h9 : 9 ≤ n := by omega
  have h1 := h.2 h9
  have h2 : k ^ 3 ≤ (k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 := sixtyfour_mul_le h9
  refine Nat.le_of_mul_le_mul_right (c := 8 ^ n) ?_ (by positivity)
  rw [← mul_pow]
  calc 8 * k ^ 3 * 8 ^ n ≤ 8 * ((k + 2) ^ 3 * 8 ^ n) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ h2)
    _ ≤ 8 * (8 * 25 ^ n) := Nat.mul_le_mul_left 8 h1
    _ = 64 * 25 ^ n := by ring
    _ ≤ (5 * 8) ^ n := h3

theorem le_of_eight_cube {k m c : ℕ} (h : 8 * k ^ 3 ≤ c) (hc : c < 8 * (m + 1) ^ 3) : k ≤ m := by
  by_contra hlt
  push Not at hlt
  have := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (Nat.succ_le_of_lt hlt) 3)
  exact absurd (this.trans h) (by simpa [Nat.succ_eq_add_one] using hc)

theorem wide_of_budget {n k : ℕ} (hn : 5 ≤ n) (h : Budget n k) : (k + 2) ^ 3 * 8 ^ n ≤ 8 * 25 ^ n := by
  by_cases h8 : n ≤ 8
  · have h1 := h.1 h8
    have key : ∀ m, k ≤ m → (m + 2) ^ 3 * 8 ^ n ≤ 8 * 25 ^ n → (k + 2) ^ 3 * 8 ^ n ≤ 8 * 25 ^ n :=
      fun m hm h2 => (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 3)).trans h2
    have : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact key 7 (le_of_eight_cube h1 (by decide)) (by decide)
    · exact key 12 (le_of_eight_cube h1 (by decide)) (by decide)
    · exact key 21 (le_of_eight_cube h1 (by decide)) (by decide)
    · exact key 36 (le_of_eight_cube h1 (by decide)) (by decide)
  · exact h.2 (by omega)

theorem ternary_of_budget {n k : ℕ} (hn : 5 ≤ n) (h : Budget n k) :
    8 * (3 ^ (n - 2) * (5 * k + 1)) ^ 3 ≤ 5 ^ (3 * n) := by
  have hw := wide_of_budget hn h
  by_cases h7 : 7 ≤ n
  · have h3 := ternary_pow_le h7
    have hp : 27 ^ n = 729 * 27 ^ (n - 2) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
      rw [Nat.add_sub_cancel_left, pow_add]; norm_num
    have h4 : 8000 * 27 ^ (n - 2) ≤ 40 ^ n := by rw [hp] at h3; omega
    have h5 : (5 * k + 1) ^ 3 ≤ 125 * (k + 2) ^ 3 := by
      calc (5 * k + 1) ^ 3 ≤ (5 * (k + 2)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = 125 * (k + 2) ^ 3 := by rw [mul_pow]; norm_num
    have e1 : (3 ^ (n - 2)) ^ 3 = 27 ^ (n - 2) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have e2 : 5 ^ (3 * n) = 125 ^ n := by rw [pow_mul]; norm_num
    rw [mul_pow, e1, e2]
    refine Nat.le_of_mul_le_mul_right (c := 8 ^ n) ?_ (by positivity)
    calc 8 * (27 ^ (n - 2) * (5 * k + 1) ^ 3) * 8 ^ n
        ≤ 8 * (27 ^ (n - 2) * (125 * (k + 2) ^ 3)) * 8 ^ n := by gcongr
      _ = 1000 * 27 ^ (n - 2) * ((k + 2) ^ 3 * 8 ^ n) := by ring
      _ ≤ 1000 * 27 ^ (n - 2) * (8 * 25 ^ n) := Nat.mul_le_mul_left _ hw
      _ = 8000 * 27 ^ (n - 2) * 25 ^ n := by ring
      _ ≤ 40 ^ n * 25 ^ n := Nat.mul_le_mul_right _ h4
      _ = 125 ^ n * 8 ^ n := by rw [← mul_pow, ← mul_pow]; norm_num
  · have key : ∀ m c, k ≤ m → 8 * (3 ^ (n - 2) * (5 * m + 1)) ^ 3 ≤ c →
        8 * (3 ^ (n - 2) * (5 * k + 1)) ^ 3 ≤ c := fun m c hm h2 =>
      (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) 3)).trans h2
    have : n = 5 ∨ n = 6 := by omega
    rcases this with rfl | rfl
    · exact key 7 _ (le_of_eight_cube (h.1 (by decide)) (by decide)) (by decide)
    · exact key 12 _ (le_of_eight_cube (h.1 (by decide)) (by decide)) (by decide)

theorem binary_of_budget {n k : ℕ} (hn : 5 ≤ n) (h : Budget n k) :
    8 * (2 ^ (n - 2) * (k + 2)) ^ 3 ≤ 5 ^ (2 * n) := by
  have hw := wide_of_budget hn h
  have e1 : 64 * (2 ^ (n - 2)) ^ 3 = 8 ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    rw [Nat.add_sub_cancel_left, ← pow_mul, mul_comm m 3, pow_mul, pow_add]; norm_num
  have e2 : 5 ^ (2 * n) = 25 ^ n := by rw [pow_mul]; norm_num
  rw [mul_pow, e2]
  rw [← e1] at hw
  have e3 : (k + 2) ^ 3 * (64 * (2 ^ (n - 2)) ^ 3) = 64 * ((2 ^ (n - 2)) ^ 3 * (k + 2) ^ 3) := by ring
  omega

theorem square_le_factorial {n : ℕ} (hn : 5 ≤ n) : ((n + 1).choose 2) ^ 2 + 2 ≤ 2 * n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h1 : (n + 1 + 1).choose 2 = (n + 1).choose 2 + (n + 1) := by
      rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right, Nat.add_comm]
    have h2 : (n + 1).choose 2 * 2 = (n + 1) * n := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self (n + 1)).two_dvd
    have h3 : n + 1 ≤ (n + 1).choose 2 := by nlinarith
    rw [h1, Nat.factorial_succ]
    set c := (n + 1).choose 2
    have h4 : (c + (n + 1)) ^ 2 ≤ 4 * c ^ 2 := by
      calc (c + (n + 1)) ^ 2 ≤ (2 * c) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * c ^ 2 := by ring
    have h5 : 6 * (2 * n.factorial) ≤ 2 * ((n + 1) * n.factorial) := by
      calc 6 * (2 * n.factorial) = 2 * (6 * n.factorial) := by ring
        _ ≤ 2 * ((n + 1) * n.factorial) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (by omega))
    omega

/-- The identity and the transpositions. -/
def small {X : Type} (t : Equiv.Perm X) : Prop := t = 1 ∨ t.IsSwap

theorem card_small_le {X : Type} [Fintype X] [Nonempty X] (T : Subgroup (Equiv.Perm X)) [Fintype T] :
    (Finset.univ.filter fun t : T => small t.1).card ≤ (Fintype.card X + 1).choose 2 := by
  let f : Sym2 X → Equiv.Perm X := Sym2.lift ⟨fun i j => Equiv.swap i j, fun i j => Equiv.swap_comm i j⟩
  rw [← Sym2.card]
  refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Sym2 X)).image f) (fun t => t.1) ?_
    (Subtype.val_injective.injOn)).trans Finset.card_image_le
  intro t ht
  have hs : small t.1 := (Finset.mem_filter.mp ht).2
  rcases hs with h | ⟨i, j, _, h⟩
  · obtain ⟨i⟩ : Nonempty X := inferInstance
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s(i, i), Finset.mem_univ _,
      (Equiv.swap_self i).trans h.symm⟩)
  · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s(i, j), Finset.mem_univ _, h.symm⟩)

theorem card_commute {T : Type} [Group T] [Fintype T] :
    (Finset.univ.filter fun p : T × T => Commute p.1 p.2).card = Nat.card (ConjClasses T) * Nat.card T := by
  rw [← card_comm_eq_card_conjClasses_mul_card, Nat.card_eq_fintype_card, Fintype.card_subtype]

section Binary
variable {A Ω X : Type} [Group A] [Fintype A] [Finite Ω] [Fintype X] [MulAction A Ω]
  [FaithfulSMul A Ω] [MulAction A X] (pi : Ω → X) (hpi : ∀ (g : A) (ω : Ω), pi (g • ω) = g • pi ω)

include hpi in
/-- Blocks of size two over a primitive group of degree at least five. -/
theorem binary_class_card_le [MulAction.IsPreprimitive A X]
    (hsize : ∀ x, Nat.card {ω : Ω // pi ω = x} = 2) (hb : 5 ≤ Fintype.card X) :
    Nat.card (ConjClasses A) ≤ 2 ^ (Fintype.card X - 2) * (Nat.card (ConjClasses (Top A X)) + 2) := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have hm := card_le_card_top (A := A) x
  have hp2 : 2 ^ Fintype.card X = 4 * 2 ^ (Fintype.card X - 2) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 ≤ Fintype.card X by omega)
    rw [hm, Nat.add_sub_cancel_left, pow_add]; norm_num
  set u := 2 ^ (Fintype.card X - 2) with hu
  set k := Nat.card (ConjClasses (Top A X))
  set m := Nat.card (Top A X)
  refine Nat.le_of_mul_le_mul_right (c := m) ?_ (by omega)
  have hkm : 1 ≤ k * m := Nat.mul_pos Nat.card_pos Nat.card_pos
  by_cases hs : ∃ t ∈ Top A X, t.IsSwap
  · obtain ⟨t, htT, hts⟩ := hs
    have htop := Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem top_preprimitive t hts htT
    have hfac : m = (Fintype.card X).factorial := by
      simp only [m]
      rw [htop, Subgroup.card_top, Nat.card_perm, Nat.card_eq_fintype_card]
    let π : A →* Top A X := (MulAction.toPermHom A X).rangeRestrict
    let _ : Fintype (Top A X) := Fintype.ofFinite _
    have hker : ∀ n ∈ π.ker, ∀ x : X, n • x = x := by
      intro n hn x
      have h1 : π n = 1 := hn
      exact DFunLike.congr_fun (congrArg Subtype.val h1) x
    let F : Top A X → ℕ := fun t => if t = 1 then 4 * u else if small t.1 then 2 * u else u
    have hF : ∀ g : A, CosetBound π.ker g (F (π g)) := by
      intro g
      simp only [F]
      split_ifs with h0 h2
      · refine (cosetBound_class _ g).mono ?_
        haveI : FaithfulSMul π.ker Ω := ⟨fun {m n} h =>
          Subtype.ext (eq_of_smul_eq_smul (α := Ω) fun ω => h ω)⟩
        rw [← hp2]
        exact class_card_le_pow_of_fixes_fibres (L := π.ker) pi
          (fun n ω => (hpi n.1 ω).trans (hker n.1 n.2 _)) 2 2 localBound_two hsize
      · obtain ⟨i, hi⟩ : ∃ i : X, g • i ≠ i := by
          by_contra hno
          push Not at hno
          exact h0 (Subtype.ext (Equiv.ext hno))
        refine cosetBound_of_moves pi hpi 2 2 2 2 (2 * u) localBound_two centralizerBound_two
          (by decide) (by decide) hsize le_rfl (fun l h1 h2 => ?_) π.ker hker g i hi
        exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega))
      · refine cosetBound_of_forall_cent_le fun y hy => ?_
        have hyg : MulAction.toPermHom A X y = (π g).1 := by
          have h1 : π (g⁻¹ * y) = 1 := mem_coset.mp hy
          have h2 : MulAction.toPermHom A X (g⁻¹ * y) = 1 := congrArg Subtype.val h1
          rw [map_mul, map_inv, inv_mul_eq_one] at h2
          exact h2.symm
        exact cent_le pi hpi hsize π.ker hker y
          (by rw [hyg]; exact fun h => h0 (Subtype.ext h)) (by rw [hyg]; exact fun h => h2 (Or.inr h))
    have main := CommutingCosetCount.class_card_mul_top_le (π := π)
      (MulAction.toPermHom A X).rangeRestrict_surjective F hF
    let U : Finset (Top A X) := Finset.univ.filter fun t => small t.1
    let C : Finset (Top A X × Top A X) := Finset.univ.filter fun p => Commute p.1 p.2
    have hU : U.card ≤ (Fintype.card X + 1).choose 2 := card_small_le _
    have hpoint : ∀ p : Top A X × Top A X, min (F p.1) (F p.2) ≤
        u + (if p ∈ U ×ˢ U then u else 0) + (if p = (1, 1) then 2 * u else 0) := by
      rintro ⟨s, t⟩
      have mem : ∀ t : Top A X, t ∈ U ↔ small t.1 := fun t => by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : small (1 : Top A X).1 := Or.inl rfl
      simp only [Finset.mem_product, mem, Prod.mk.injEq, F]
      by_cases hs1 : s = 1
      · by_cases ht1 : t = 1
        · simp only [hs1, ht1, h1, if_true, and_self, min_self]; omega
        · by_cases hts : small t.1
          · simp only [hs1, ht1, h1, hts, if_true, if_false, and_self, and_false]; omega
          · simp only [hs1, ht1, h1, hts, if_true, if_false, and_false]; omega
      · by_cases hss : small s.1
        · by_cases ht1 : t = 1
          · simp only [hs1, ht1, h1, hss, if_true, if_false, and_self, false_and]; omega
          · by_cases hts : small t.1
            · simp only [hs1, ht1, hss, hts, if_true, if_false, and_self, false_and]; omega
            · simp only [hs1, ht1, hss, hts, if_true, if_false, and_false]; omega
        · simp only [hs1, hss, if_false, false_and]; omega
    have hsum : ∑ p ∈ C, min (F p.1) (F p.2) ≤ C.card * u + (U.card * U.card) * u + 2 * u := by
      refine (Finset.sum_le_sum fun p _ => hpoint p).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      refine Nat.add_le_add (Nat.add_le_add_left ?_ _) ?_
      · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← Finset.card_product]
        refine Nat.mul_le_mul_right _ (Finset.card_le_card fun p hp => (Finset.mem_filter.mp hp).2)
      · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        refine (Nat.mul_le_mul_right _ ?_).trans (one_mul _).le
        refine Finset.card_le_one.mpr fun p hp q hq => ?_
        rw [(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2]
    have hC : C.card = k * m := card_commute
    have hsq : U.card * U.card + 2 ≤ 2 * m := by
      have h1 := square_le_factorial hb
      rw [← hfac, pow_two] at h1
      exact (Nat.add_le_add_right (Nat.mul_le_mul hU hU) 2).trans h1
    calc Nat.card (ConjClasses A) * m ≤ C.card * u + (U.card * U.card) * u + 2 * u := main.trans hsum
      _ = u * (k * m + (U.card * U.card + 2)) := by rw [hC]; ring
      _ ≤ u * (k * m + 2 * m) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hsq _)
      _ = u * (k + 2) * m := by ring
  · push Not at hs
    have main := class_card_mul_top_le_no_swap pi hpi localBound_two hsize hs
    rw [hp2] at main
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkm
    have e1 : (k * m - 1) * u = d * u := by rw [hd, Nat.add_sub_cancel_left]
    calc Nat.card (ConjClasses A) * m ≤ 4 * u + (k * m - 1) * u := main
      _ = u * (1 + d + 3) := by rw [e1]; ring
      _ = u * (k * m + 3) := by rw [hd]
      _ ≤ u * (k * m + 2 * m) := Nat.mul_le_mul_left _ (by omega)
      _ = u * (k + 2) * m := by ring

include hpi in
/-- Blocks of size three over a transitive group of degree at least five. -/
theorem ternary_class_card_le [MulAction.IsPretransitive A X]
    (hsize : ∀ x, Nat.card {ω : Ω // pi ω = x} = 3) (hb : 5 ≤ Fintype.card X) :
    Nat.card (ConjClasses A) ≤ 3 ^ (Fintype.card X - 2) * (5 * Nat.card (ConjClasses (Top A X)) + 1) := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have hm := card_le_card_top (A := A) x
  have hp2 : 3 ^ Fintype.card X = 9 * 3 ^ (Fintype.card X - 2) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 ≤ Fintype.card X by omega)
    rw [hm, Nat.add_sub_cancel_left, pow_add]; norm_num
  have main := class_card_mul_top_le pi hpi 3 3 3 5 (5 * 3 ^ (Fintype.card X - 2)) localBound_three
    centralizerBound_three (by decide) (by decide) hsize le_rfl (fun l h1 h2 => by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
      have e : Fintype.card X - 2 = (Fintype.card X - l) + (d + 1) := by omega
      rw [e, pow_add, pow_succ]
      have : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by decide)
      change 6 * _ ≤ _
      nlinarith [Nat.zero_le (3 ^ (Fintype.card X - l))])
  rw [hp2] at main
  set u := 3 ^ (Fintype.card X - 2)
  set k := Nat.card (ConjClasses (Top A X))
  set m := Nat.card (Top A X)
  refine Nat.le_of_mul_le_mul_right (c := m) ?_ (by omega)
  have hkm : 1 ≤ k * m := Nat.mul_pos Nat.card_pos Nat.card_pos
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkm
  have e1 : (k * m - 1) * (5 * u) = d * (5 * u) := by rw [hd, Nat.add_sub_cancel_left]
  calc Nat.card (ConjClasses A) * m ≤ 9 * u + (k * m - 1) * (5 * u) := main
    _ = u * (5 * (1 + d) + 4) := by rw [e1]; ring
    _ = u * (5 * (k * m) + 4) := by rw [hd]
    _ ≤ u * (5 * (k * m) + m) := Nat.mul_le_mul_left _ (by omega)
    _ = u * (5 * k + 1) * m := by ring

end Binary

theorem smallBlockCase (h : PrimitiveBudget) : SmallBlockCase := by
  intro G Y X _ _ _ _ _ _ _ _ pi a hpi hsize ha hb _
  have hprim : MulAction.IsPreprimitive (Top G X) X := top_preprimitive
  have hB := h (Top G X) X (by rwa [Nat.card_eq_fintype_card])
  rw [Nat.card_eq_fintype_card] at hB
  rcases ha with rfl | rfl
  · exact (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (binary_class_card_le pi hpi hsize hb) 3)).trans
      (binary_of_budget hb hB)
  · exact (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (ternary_class_card_le pi hpi hsize hb) 3)).trans
      (ternary_of_budget hb hB)

/-- The strengthened bound for all permutation groups follows from the bound for primitive groups. -/
theorem faithfulStrong_of_primitiveBudget (h : PrimitiveBudget) (n : ℕ) (hn : 1 ≤ n) : FaithfulStrong n :=
  faithfulStrong (fun G Y _ _ _ _ _ _ h5 => strong_of_budget (h G Y h5)) (smallBlockCase h) n hn

end SymmetricSubgroupAsymptotics.StrongClassBoundPrimitiveReduction
