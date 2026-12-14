import SymmetricSubgroupAsymptotics.Binary.BlockSystemClassCount
import Mathlib.GroupTheory.Perm.Support

/-! Blocks of size two, when no element of the group of block permutations is a transposition: every
element that moves a block contributes at most `2^(b-2)`. -/
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryBlockNoSwapCount
open CommutingCosetCount BlockCosetClassBound BlockSystemClassCount

theorem perm_two_eq {Y : Type} [Finite Y] (hY : Nat.card Y = 2) (σ τ : Equiv.Perm Y)
    (hσ : σ ≠ 1) (hτ : τ ≠ 1) : σ = τ := by
  letI : Fintype (Equiv.Perm Y) := Fintype.ofFinite _
  by_contra h
  have h3 : ({1, σ, τ} : Finset (Equiv.Perm Y)).card = 3 :=
    Finset.card_eq_three.mpr ⟨1, σ, τ, hσ.symm, hτ.symm, h, rfl⟩
  have h4 := Finset.card_le_univ ({1, σ, τ} : Finset (Equiv.Perm Y))
  have h5 : Fintype.card (Equiv.Perm Y) = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_perm, hY]; rfl
  omega

/-- A permutation that is neither the identity nor a transposition has two points whose orbits are met
outside these points. -/
theorem exists_two_points {X : Type} (t : Equiv.Perm X) (h1 : t ≠ 1) (h2 : ¬t.IsSwap) :
    ∃ p q i j : X, p ≠ q ∧ i ≠ p ∧ i ≠ q ∧ j ≠ p ∧ j ≠ q ∧ t i = p ∧ (t j = q ∨ t (t j) = q) := by
  obtain ⟨i, hi⟩ : ∃ i, t i ≠ i := by
    by_contra hno
    push Not at hno
    exact h1 (Equiv.ext hno)
  by_cases hii : t (t i) = i
  · have hne : t ≠ Equiv.swap i (t i) := fun h => h2 ⟨i, t i, hi.symm, h⟩
    obtain ⟨j, hj⟩ : ∃ j, t j ≠ Equiv.swap i (t i) j := by
      by_contra hno
      push Not at hno
      exact hne (Equiv.ext hno)
    have hji : j ≠ i := by rintro rfl; exact hj (Equiv.swap_apply_left _ _).symm
    have hjt : j ≠ t i := by rintro rfl; exact hj (by rw [Equiv.swap_apply_right, hii])
    rw [Equiv.swap_apply_of_ne_of_ne hji hjt] at hj
    refine ⟨t i, t j, i, j, fun h => hji (t.injective h).symm, hi.symm, ?_, hjt, hj.symm, rfl, Or.inl rfl⟩
    intro h
    exact hjt (t.injective (h.symm.trans hii.symm))
  · exact ⟨t i, t (t i), i, i, fun h => hi (t.injective h).symm, hi.symm, fun h => hii h.symm, hi.symm,
      fun h => hii h.symm, rfl, Or.inr rfl⟩

variable {A Ω X : Type} [Group A] [Fintype A] [Finite Ω] [Fintype X] [MulAction A Ω]
  [FaithfulSMul A Ω] [MulAction A X] (pi : Ω → X) (hpi : ∀ (g : A) (ω : Ω), pi (g • ω) = g • pi ω)

include hpi in
theorem cent_le (hsize : ∀ x, Nat.card {ω : Ω // pi ω = x} = 2) (N : Subgroup A)
    (hN : ∀ n ∈ N, ∀ x : X, n • x = x) (y : A) (h1 : MulAction.toPermHom A X y ≠ 1)
    (h2 : ¬(MulAction.toPermHom A X y).IsSwap) : cent N y ≤ 2 ^ (Fintype.card X - 2) := by
  have hfix : ∀ (n : N) (ω : Ω), pi (n • ω) = pi ω := fun n ω => (hpi n.1 ω).trans (hN n.1 n.2 _)
  let ρ : ∀ x, N →* Equiv.Perm {ω : Ω // pi ω = x} := fun x => fibreHom pi hfix x
  have hstep : ∀ (n : N), Commute y n → ∀ x, ρ (y • x) n = 1 ↔ ρ x n = 1 := by
    intro n hn x
    have hc : ∀ ω : Ω, (n : A) • y • ω = y • (n : A) • ω := fun ω => by
      rw [smul_smul, smul_smul, hn.eq]
    constructor
    · intro h
      refine Equiv.ext fun ω => Subtype.ext ?_
      have hb : pi (y • ω.1) = y • x := by rw [hpi, ω.2]
      have h3 := DFunLike.congr_fun h (⟨y • ω.1, hb⟩ : {ω : Ω // pi ω = y • x})
      have h4 : (n : A) • y • ω.1 = y • ω.1 := congrArg Subtype.val h3
      rw [hc] at h4
      exact (MulAction.injective y) h4
    · intro h
      refine Equiv.ext fun ω => Subtype.ext ?_
      have hb : pi (y⁻¹ • ω.1) = x := by rw [hpi, ω.2, inv_smul_smul]
      have h3 := DFunLike.congr_fun h (⟨y⁻¹ • ω.1, hb⟩ : {ω : Ω // pi ω = x})
      have h4 : (n : A) • y⁻¹ • ω.1 = y⁻¹ • ω.1 := congrArg Subtype.val h3
      have h5 := hc (y⁻¹ • ω.1)
      rw [h4, smul_inv_smul] at h5
      exact h5
  obtain ⟨p, q, i, j, hpq, hip, hiq, hjp, hjq, hp, hq⟩ := exists_two_points _ h1 h2
  have hp' : y • i = p := hp
  have hdet : ∀ n : N, Commute y n → (ρ p n = 1 ↔ ρ i n = 1) ∧ (ρ q n = 1 ↔ ρ j n = 1) := by
    intro n hn
    refine ⟨by rw [← hp']; exact hstep n hn i, ?_⟩
    rcases hq with hq | hq
    · have hq' : y • j = q := hq
      rw [← hq']; exact hstep n hn j
    · have hq' : y • y • j = q := hq
      rw [← hq']; exact (hstep n hn (y • j)).trans (hstep n hn j)
  have hcent : cent N y = Nat.card {m : N // Commute y m} := by
    unfold cent
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij' (fun m hm => ⟨m, (Finset.mem_filter.mp hm).2.1⟩) (fun m _ => m.1) ?_ ?_ ?_ ?_
    · intro m hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2.2⟩
    · intro m hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2, (Finset.mem_filter.mp hm).2⟩
    · intro m _; rfl
    · intro m _; rfl
  have hcard : Fintype.card {x : X // x ∉ ({p, q} : Finset X)} = Fintype.card X - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair hpq]
  rw [hcent, ← hcard]
  have hfun : Nat.card ({x : X // x ∉ ({p, q} : Finset X)} → Bool) =
      2 ^ Fintype.card {x : X // x ∉ ({p, q} : Finset X)} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool]
  rw [← hfun]
  refine Nat.card_le_card_of_injective (fun m x => decide (ρ x.1 m.1 = 1)) ?_
  intro m n hmn
  have hiff : ∀ x, x ∉ ({p, q} : Finset X) → (ρ x m.1 = 1 ↔ ρ x n.1 = 1) := fun x hx =>
    decide_eq_decide.mp (congrFun hmn ⟨x, hx⟩)
  have hi := hiff i (by simp [hip, hiq])
  have hj := hiff j (by simp [hjp, hjq])
  have hall : ∀ x, ρ x m.1 = 1 ↔ ρ x n.1 = 1 := by
    intro x
    by_cases hx : x ∈ ({p, q} : Finset X)
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ((hdet m.1 m.2).1.trans hi).trans (hdet n.1 n.2).1.symm
      · rw [Finset.mem_singleton.mp hx]
        exact ((hdet m.1 m.2).2.trans hj).trans (hdet n.1 n.2).2.symm
    · exact hiff x hx
  refine Subtype.ext (Subtype.ext (eq_of_smul_eq_smul (α := Ω) fun ω => ?_))
  have heq : ρ (pi ω) m.1 = ρ (pi ω) n.1 := by
    by_cases h : ρ (pi ω) m.1 = 1
    · rw [h, (hall _).mp h]
    · exact perm_two_eq (hsize _) _ _ h fun h' => h ((hall _).mpr h')
  exact congrArg Subtype.val (DFunLike.congr_fun heq (⟨ω, rfl⟩ : {η : Ω // pi η = pi ω}))

include hpi in
theorem class_card_mul_top_le_no_swap (hc : LocalBound 2 2)
    (hsize : ∀ x, Nat.card {ω : Ω // pi ω = x} = 2)
    (hns : ∀ t ∈ Top A X, ¬t.IsSwap) :
    Nat.card (ConjClasses A) * Nat.card (Top A X) ≤ 2 ^ Fintype.card X +
      (Nat.card (ConjClasses (Top A X)) * Nat.card (Top A X) - 1) * 2 ^ (Fintype.card X - 2) := by
  let π : A →* Top A X := (MulAction.toPermHom A X).rangeRestrict
  letI : Fintype (Top A X) := Fintype.ofFinite _
  have hker : ∀ n ∈ π.ker, ∀ x : X, n • x = x := by
    intro n hn x
    have h1 : π n = 1 := hn
    exact DFunLike.congr_fun (congrArg Subtype.val h1) x
  refine class_card_mul_top_le_two_levels π (MulAction.toPermHom A X).rangeRestrict_surjective _ _ ?_ ?_
  · intro x _
    refine (cosetBound_class _ x).mono ?_
    haveI : FaithfulSMul π.ker Ω := ⟨fun {m n} h =>
      Subtype.ext (eq_of_smul_eq_smul (α := Ω) fun ω => h ω)⟩
    exact class_card_le_pow_of_fixes_fibres (L := π.ker) pi
      (fun n ω => (hpi n.1 ω).trans (hker n.1 n.2 _)) 2 2 hc hsize
  · intro g hg
    refine cosetBound_of_forall_cent_le fun y hy => ?_
    have hyg : MulAction.toPermHom A X y = MulAction.toPermHom A X g := by
      have h1 : π (g⁻¹ * y) = 1 := mem_coset.mp hy
      have h2 : MulAction.toPermHom A X (g⁻¹ * y) = 1 := congrArg Subtype.val h1
      rw [map_mul, map_inv, inv_mul_eq_one] at h2
      exact h2.symm
    refine cent_le pi hpi hsize π.ker hker y ?_ (hns _ ⟨y, rfl⟩)
    rw [hyg]
    exact fun h => hg (Subtype.ext h)

end SymmetricSubgroupAsymptotics.BinaryBlockNoSwapCount
