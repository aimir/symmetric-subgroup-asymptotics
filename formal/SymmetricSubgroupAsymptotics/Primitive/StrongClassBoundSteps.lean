import SymmetricSubgroupAsymptotics.Binary.BinaryBlockNoSwapCount
import SymmetricSubgroupAsymptotics.GroupTheory.SmallDegreeLocalBounds
import SymmetricSubgroupAsymptotics.GroupTheory.PermutationCharacterRankSplit
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! The strengthened class bound `8·k^3 ≤ 5^n` for permutation groups of degree `n ≥ 5`: the steps for
intransitive groups and for block systems. -/
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.StrongClassBoundSteps
open CommutingCosetCount BlockCosetClassBound BlockSystemClassCount SmallDegreeLocalBounds

/-- The induction statement for one degree `n` and one class number `k`. -/
def Strong (n k : ℕ) : Prop :=
  (n = 1 → k ≤ 1) ∧ (n = 2 → k ≤ 2) ∧ (n = 3 → k ≤ 3) ∧ (n = 4 → k ≤ 5) ∧ (5 ≤ n → 8 * k ^ 3 ≤ 5 ^ n)

/-- The induction statement for all faithful actions of degree `n`. -/
def FaithfulStrong (n : ℕ) : Prop :=
  ∀ (G Y : Type) [Group G] [Finite G] [Finite Y] [MulAction G Y] [FaithfulSMul G Y],
    Nat.card Y = n → Strong n (Nat.card (ConjClasses G))

theorem cube_le_of_strong {n k : ℕ} (hn : 1 ≤ n) (h : Strong n k) : k ^ 3 ≤ 5 ^ n := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  by_cases h : 5 ≤ n
  · have := h5 h; omega
  · have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact (Nat.pow_le_pow_left (h1 rfl) 3).trans (by decide)
    · exact (Nat.pow_le_pow_left (h2 rfl) 3).trans (by decide)
    · exact (Nat.pow_le_pow_left (h3 rfl) 3).trans (by decide)
    · exact (Nat.pow_le_pow_left (h4 rfl) 3).trans (by decide)

/-- Two orbits or invariant sets. -/
theorem product_step {a b k l : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 5 ≤ a + b)
    (hk : Strong a k) (hl : Strong b l) : 8 * (k * l) ^ 3 ≤ 5 ^ (a + b) := by
  have hk3 := cube_le_of_strong ha hk
  have hl3 := cube_le_of_strong hb hl
  rw [mul_pow, pow_add]
  by_cases h5 : 5 ≤ a
  · calc 8 * (k ^ 3 * l ^ 3) = (8 * k ^ 3) * l ^ 3 := by ring
      _ ≤ 5 ^ a * 5 ^ b := Nat.mul_le_mul (hk.2.2.2.2 h5) hl3
  by_cases h6 : 5 ≤ b
  · calc 8 * (k ^ 3 * l ^ 3) = k ^ 3 * (8 * l ^ 3) := by ring
      _ ≤ 5 ^ a * 5 ^ b := Nat.mul_le_mul hk3 (hl.2.2.2.2 h6)
  obtain ⟨k1, k2, k3, k4, _⟩ := hk
  obtain ⟨l1, l2, l3, l4, _⟩ := hl
  have key : ∀ p q c : ℕ, k ≤ p → l ≤ q → 8 * (p ^ 3 * q ^ 3) ≤ c → 8 * (k ^ 3 * l ^ 3) ≤ c :=
    fun p q c hp hq h => (Nat.mul_le_mul_left 8 (Nat.mul_le_mul (Nat.pow_le_pow_left hp 3)
      (Nat.pow_le_pow_left hq 3))).trans h
  have ha' : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  have hb' : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
    first
    | omega
    | exact key 1 5 _ (k1 rfl) (l4 rfl) (by decide)
    | exact key 5 1 _ (k4 rfl) (l1 rfl) (by decide)
    | exact key 2 3 _ (k2 rfl) (l3 rfl) (by decide)
    | exact key 3 2 _ (k3 rfl) (l2 rfl) (by decide)
    | exact key 2 5 _ (k2 rfl) (l4 rfl) (by decide)
    | exact key 5 2 _ (k4 rfl) (l2 rfl) (by decide)
    | exact key 3 3 _ (k3 rfl) (l3 rfl) (by decide)
    | exact key 3 5 _ (k3 rfl) (l4 rfl) (by decide)
    | exact key 5 3 _ (k4 rfl) (l3 rfl) (by decide)
    | exact key 5 5 _ (k4 rfl) (l4 rfl) (by decide)

theorem eight_cube_le_eight_pow {b t : ℕ} (hb : 2 ≤ b) (ht : Strong b t) : 8 * t ^ 3 ≤ 8 ^ b := by
  obtain ⟨_, h2, h3, h4, h5⟩ := ht
  by_cases h : 5 ≤ b
  · exact (h5 h).trans (Nat.pow_le_pow_left (by decide) b)
  · have : b = 2 ∨ b = 3 ∨ b = 4 := by omega
    rcases this with rfl | rfl | rfl
    · exact (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (h2 rfl) 3)).trans (by decide)
    · exact (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (h3 rfl) 3)).trans (by decide)
    · exact (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (h4 rfl) 3)).trans (by decide)

section Block
variable {A Ω X : Type} [Group A] [Fintype A] [Finite Ω] [Fintype X] [MulAction A Ω]
  [FaithfulSMul A Ω] [MulAction A X] (pi : Ω → X) (hpi : ∀ (g : A) (ω : Ω), pi (g • ω) = g • pi ω)

include hpi in
theorem class_card_le_pow_mul_top (a c : ℕ) (hc : LocalBound a c)
    (hsize : ∀ x, Nat.card {ω : Ω // pi ω = x} = a) :
    Nat.card (ConjClasses A) ≤ c ^ Fintype.card X * Nat.card (ConjClasses (Top A X)) := by
  let N := (MulAction.toPermHom A X).ker
  have hN : ∀ n ∈ N, ∀ x : X, n • x = x := fun n hn x =>
    DFunLike.congr_fun (show MulAction.toPermHom A X n = 1 from hn) x
  haveI : FaithfulSMul N Ω := ⟨fun {m n} h =>
    Subtype.ext (eq_of_smul_eq_smul (α := Ω) fun ω => h ω)⟩
  have h1 := conjugacyClass_card_le_normal_mul_quotient N
  have h2 := class_card_le_pow_of_fixes_fibres (L := N) pi
    (fun n ω => (hpi n.1 ω).trans (hN n.1 n.2 _)) a c hc hsize
  let e := QuotientGroup.quotientKerEquivRange (MulAction.toPermHom A X)
  have h3 : Nat.card (ConjClasses (A ⧸ N)) ≤ Nat.card (ConjClasses (Top A X)) :=
    Nat.card_le_card_of_surjective (ConjClasses.map e.symm.toMonoidHom)
      (ConjClasses.map_surjective e.symm.surjective)
  exact h1.trans (Nat.mul_le_mul h2 h3)

include hpi in
/-- Blocks of size at least five. -/
theorem large_block_step (a : ℕ) (ha : 5 ≤ a) (hsize : ∀ x, Nat.card {ω : Ω // pi ω = x} = a)
    (hb : 2 ≤ Fintype.card X) (hlocal : FaithfulStrong a)
    (htop : Strong (Fintype.card X) (Nat.card (ConjClasses (Top A X)))) :
    8 * Nat.card (ConjClasses A) ^ 3 ≤ 5 ^ (a * Fintype.card X) := by
  let P : ℕ → Prop := fun c => 8 * c ^ 3 ≤ 5 ^ a
  let c := Nat.findGreatest P (5 ^ a)
  have hPc : P c := Nat.findGreatest_spec (m := 0) (Nat.zero_le _) (by simp [P])
  have hc : LocalBound a c := by
    intro Y _ hY L
    have h := (hlocal L Y hY).2.2.2.2 ha
    refine Nat.le_findGreatest ?_ h
    have h1 : Nat.card (ConjClasses L) ≤ Nat.card (ConjClasses L) ^ 3 := Nat.le_self_pow (by decide) _
    omega
  have hk := class_card_le_pow_mul_top pi hpi a c hc hsize
  set b := Fintype.card X
  set t := Nat.card (ConjClasses (Top A X))
  have h8 := eight_cube_le_eight_pow hb htop
  calc 8 * Nat.card (ConjClasses A) ^ 3 ≤ 8 * (c ^ b * t) ^ 3 :=
        Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hk 3)
    _ = (8 * t ^ 3) * (c ^ 3) ^ b := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm b 3]; ring
    _ ≤ 8 ^ b * (c ^ 3) ^ b := Nat.mul_le_mul_right _ h8
    _ = (8 * c ^ 3) ^ b := (mul_pow 8 (c ^ 3) b).symm
    _ ≤ (5 ^ a) ^ b := Nat.pow_le_pow_left hPc b
    _ = 5 ^ (a * b) := (pow_mul 5 a b).symm

include hpi in
/-- At least five blocks of size four. -/
theorem four_block_step (hsize : ∀ x, Nat.card {ω : Ω // pi ω = x} = 4) (hb : 5 ≤ Fintype.card X)
    (htop : Strong (Fintype.card X) (Nat.card (ConjClasses (Top A X)))) :
    8 * Nat.card (ConjClasses A) ^ 3 ≤ 5 ^ (4 * Fintype.card X) := by
  have hk := class_card_le_pow_mul_top pi hpi 4 5 localBound_four hsize
  set b := Fintype.card X
  set t := Nat.card (ConjClasses (Top A X))
  calc 8 * Nat.card (ConjClasses A) ^ 3 ≤ 8 * (5 ^ b * t) ^ 3 :=
        Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hk 3)
    _ = 5 ^ (3 * b) * (8 * t ^ 3) := by rw [mul_pow, ← pow_mul, Nat.mul_comm b 3]; ring
    _ ≤ 5 ^ (3 * b) * 5 ^ b := Nat.mul_le_mul_left _ (htop.2.2.2.2 hb)
    _ = 5 ^ (4 * b) := by rw [← pow_add]; congr 1; ring

theorem card_le_card_top [MulAction.IsPretransitive A X] (x : X) : Fintype.card X ≤ Nat.card (Top A X) := by
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_surjective (fun t : Top A X => t.1 x) fun y => ?_
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq A x y
  exact ⟨⟨_, g, rfl⟩, hg⟩

/-- The arithmetic of two levels: `k·m ≤ p + (t·m - 1)·B` with `m ≥ b`. -/
theorem two_level_le {k m p t t₀ B b K : ℕ} (h : k * m ≤ p + (t * m - 1) * B) (hm : b ≤ m) (hb : 1 ≤ b)
    (ht : t ≤ t₀) (ht₀ : 1 ≤ t₀) (hpB : B ≤ p) (hK : p - B < b * (K + 1 - t₀ * B)) (hKB : t₀ * B ≤ K) : k ≤ K := by
  by_contra hlt
  push Not at hlt
  have h1 : (t * m - 1) * B ≤ t₀ * m * B - B := by
    rw [Nat.sub_mul, one_mul]
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)) _
  have h2 : (K + 1) * m ≤ k * m := Nat.mul_le_mul_right _ hlt
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hKB
  have h3 : K + 1 - t₀ * B = d + 1 := by omega
  rw [h3] at hK
  have h4 : b * (d + 1) ≤ m * (d + 1) := Nat.mul_le_mul_right _ hm
  have h5 : (K + 1) * m = t₀ * m * B + m * (d + 1) := by rw [hd]; ring
  have hz : B ≤ t₀ * m * B := Nat.le_mul_of_pos_left B (Nat.mul_pos ht₀ (hb.trans hm))
  omega

include hpi in
/-- The exceptional block shapes with blocks of size three or four and at most four blocks. -/
theorem small_block_step [MulAction.IsPretransitive A X] (a : ℕ) (ha : a = 3 ∨ a = 4)
    (hsize : ∀ x, Nat.card {ω : Ω // pi ω = x} = a) (hb2 : 2 ≤ Fintype.card X) (hb4 : Fintype.card X ≤ 4)
    (htop : Strong (Fintype.card X) (Nat.card (ConjClasses (Top A X)))) :
    8 * Nat.card (ConjClasses A) ^ 3 ≤ 5 ^ (a * Fintype.card X) := by
  obtain ⟨x⟩ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hm := card_le_card_top (A := A) x
  obtain ⟨_, t2, t3, t4, _⟩ := htop
  have fin : ∀ K c : ℕ, Nat.card (ConjClasses A) ≤ K → 8 * K ^ 3 ≤ c →
      8 * Nat.card (ConjClasses A) ^ 3 ≤ c := fun K c h1 h2 =>
    (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h1 3)).trans h2
  have hb : Fintype.card X = 2 ∨ Fintype.card X = 3 ∨ Fintype.card X = 4 := by omega
  rcases ha with rfl | rfl
  · have main := fun B => class_card_mul_top_le pi hpi 3 3 3 5 B localBound_three centralizerBound_three
      (by decide) (by decide) hsize
    rcases hb with hb | hb | hb <;> rw [hb] at main hm ⊢
    · exact fin 12 _ (two_level_le (main 5 (by decide) (fun l h1 h2 => by omega)) hm (by decide) (t2 hb)
        (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact fin 49 _ (two_level_le (main 15 (by decide)
        (fun l h1 h2 => by interval_cases l; decide)) hm (by decide) (t3 hb)
        (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact fin 234 _ (two_level_le (main 45 (by decide)
        (fun l h1 h2 => by interval_cases l <;> decide)) hm (by decide) (t4 hb)
        (by decide) (by decide) (by decide) (by decide)) (by decide)
  · have main := fun B => class_card_mul_top_le pi hpi 4 5 8 16 B localBound_four centralizerBound_four
      (by decide) (by decide) hsize
    rcases hb with hb | hb | hb <;> rw [hb] at main hm ⊢
    · exact fin 36 _ (two_level_le (main 16 (by decide) (fun l h1 h2 => by omega)) hm (by decide) (t2 hb)
        (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact fin 255 _ (two_level_le (main 80 (by decide)
        (fun l h1 h2 => by interval_cases l; decide)) hm (by decide) (t3 hb)
        (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact fin 2056 _ (two_level_le (main 400 (by decide)
        (fun l h1 h2 => by interval_cases l <;> decide)) hm (by decide) (t4 hb)
        (by decide) (by decide) (by decide) (by decide)) (by decide)

end Block
end SymmetricSubgroupAsymptotics.StrongClassBoundSteps
