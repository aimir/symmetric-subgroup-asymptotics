import SymmetricSubgroupAsymptotics.GroupTheory.CommutingCosetCount
import SymmetricSubgroupAsymptotics.GroupTheory.SubgroupProductClassBound
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finite.Perm

/-! Class bounds for a group with a block system, coset by coset over the group of block
permutations. An element that moves a block contributes at most `c^(b-2) * w`, where `c` bounds the
class numbers on one block, `b` is the number of blocks and `w` is a bound for one moved cycle. -/
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BlockCosetClassBound
open CommutingCosetCount

/-- `c` bounds the class number of every permutation group of degree `a`. -/
def LocalBound (a c : ℕ) : Prop :=
  ∀ (Y : Type) [Finite Y], Nat.card Y = a → ∀ L : Subgroup (Equiv.Perm Y), Nat.card (ConjClasses L) ≤ c

/-- `e` bounds the centralizer of every nontrivial permutation of degree `a`. -/
def CentralizerBound (a e : ℕ) : Prop :=
  ∀ (Y : Type) [Finite Y], Nat.card Y = a → ∀ u : Equiv.Perm Y, u ≠ 1 →
    Nat.card {σ : Equiv.Perm Y // Commute u σ} ≤ e

theorem class_card_le_of_injective {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
    (f : G →* H) (hf : Function.Injective f) (c : ℕ)
    (hc : ∀ L : Subgroup H, Nat.card (ConjClasses L) ≤ c) : Nat.card (ConjClasses G) ≤ c := by
  let e : G ≃* f.range := MonoidHom.ofInjective hf
  exact (Nat.card_le_card_of_surjective (ConjClasses.map e.symm.toMonoidHom)
    (ConjClasses.map_surjective e.symm.surjective)).trans (hc _)

/-- The permutation of one fibre induced by a group that fixes every fibre. -/
def fibreHom {L Ω X : Type} [Group L] [MulAction L Ω] (pi : Ω → X)
    (h : ∀ (l : L) (ω : Ω), pi (l • ω) = pi ω) (x : X) : L →* Equiv.Perm {ω : Ω // pi ω = x} where
  toFun l := ⟨fun ω => ⟨l • ω.1, (h l ω.1).trans ω.2⟩, fun ω => ⟨l⁻¹ • ω.1, (h l⁻¹ ω.1).trans ω.2⟩,
    fun ω => Subtype.ext (inv_smul_smul l ω.1), fun ω => Subtype.ext (smul_inv_smul l ω.1)⟩
  map_one' := Equiv.ext fun ω => Subtype.ext (one_smul L ω.1)
  map_mul' l m := Equiv.ext fun ω => Subtype.ext (mul_smul l m ω.1)

theorem fibreHom_apply {L Ω X : Type} [Group L] [MulAction L Ω] (pi : Ω → X)
    (h : ∀ (l : L) (ω : Ω), pi (l • ω) = pi ω) (x : X) (l : L) (ω : {ω : Ω // pi ω = x}) :
    ((fibreHom pi h x l ω : {ω : Ω // pi ω = x}) : Ω) = l • ω.1 := rfl

/-- A faithful group that fixes every fibre has at most `c^|X|` classes. -/
theorem class_card_le_pow_of_fixes_fibres {L Ω X : Type} [Group L] [Finite L] [Finite Ω] [Fintype X]
    [MulAction L Ω] [FaithfulSMul L Ω] (pi : Ω → X) (h : ∀ (l : L) (ω : Ω), pi (l • ω) = pi ω)
    (a c : ℕ) (hc : LocalBound a c) (hsize : ∀ x, Nat.card {ω : Ω // pi ω = x} = a) :
    Nat.card (ConjClasses L) ≤ c ^ Fintype.card X := by
  have hh := conjugacyClass_card_le_finite_coordinate_bounds
    (fun x : X => Equiv.Perm {ω : Ω // pi ω = x}) (fun _ => c)
    (fun x M => hc _ (hsize x) M) L (fun x => fibreHom pi h x) (by
      intro l m hlm
      refine eq_of_smul_eq_smul (α := Ω) fun ω => ?_
      have h1 := congrFun hlm (pi ω)
      exact congrArg Subtype.val (DFunLike.congr_fun h1 ⟨ω, rfl⟩))
  simpa only [Finset.prod_const, Finset.card_univ] using hh

section Cycle
variable {H Ω X : Type} [Group H] [Fintype H] [Finite Ω] [MulAction H Ω] [FaithfulSMul H Ω]
  [MulAction H X] (pi : Ω → X) (hpi : ∀ (g : H) (ω : Ω), pi (g • ω) = g • pi ω)
  (M : Subgroup H) (O : Set X) (hM : ∀ m ∈ M, ∀ x : X, m • x = x)
  (hout : ∀ m ∈ M, ∀ ω : Ω, pi ω ∉ O → m • ω = ω) (i : X)

include hpi hM in
theorem fixes (m : M) (ω : Ω) : pi (m • ω) = pi ω :=
  (hpi m.1 ω).trans (hM m.1 m.2 _)

include hpi hM hout in
/-- An element of `M` that commutes with `y` is determined by its action on one block, if the powers of
`y` carry that block to all blocks moved by `M`. -/
theorem eq_of_agree (y : H) (hO : ∀ x ∈ O, ∃ k : ℤ, y ^ k • i = x) (m n : M)
    (hm : Commute y m) (hn : Commute y n)
    (h : fibreHom pi (fixes pi hpi M hM) i m = fibreHom pi (fixes pi hpi M hM) i n) : m = n := by
  refine Subtype.ext (eq_of_smul_eq_smul (α := Ω) fun ω => ?_)
  by_cases hω : pi ω ∈ O
  · obtain ⟨k, hk⟩ := hO _ hω
    have hb : pi ((y ^ k)⁻¹ • ω) = i := by rw [hpi, ← hk, inv_smul_smul]
    have h0 := DFunLike.congr_fun h (⟨(y ^ k)⁻¹ • ω, hb⟩ : {ω : Ω // pi ω = i})
    have h1 : (m : H) • (y ^ k)⁻¹ • ω = (n : H) • (y ^ k)⁻¹ • ω := congrArg Subtype.val h0
    have hm' : (m : H) * (y ^ k)⁻¹ = (y ^ k)⁻¹ * m := ((hm.zpow_left k).inv_left).eq.symm
    have hn' : (n : H) * (y ^ k)⁻¹ = (y ^ k)⁻¹ * n := ((hn.zpow_left k).inv_left).eq.symm
    rw [smul_smul, smul_smul, hm', hn', mul_smul, mul_smul] at h1
    exact (MulAction.injective _) h1
  · rw [hout m m.2 ω hω, hout n n.2 ω hω]

include hpi hM hout in
theorem cent_le_of_set (e : ℕ) (y : H)
    (hO : ∀ x ∈ O, ∃ k : ℤ, y ^ k • i = x) (P : Equiv.Perm {ω : Ω // pi ω = i} → Prop)
    (hP : ∀ m : M, Commute y m → P (fibreHom pi (fixes pi hpi M hM) i m))
    (he : Nat.card {σ // P σ} ≤ e) : cent M y ≤ e := by
  refine le_trans ?_ he
  have hc : cent M y = Nat.card {m : M // Commute y m} := by
    unfold cent
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij' (fun m hm => ⟨m, (Finset.mem_filter.mp hm).2.1⟩) (fun m _ => m.1) ?_ ?_ ?_ ?_
    · intro m hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2.2⟩
    · intro m hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2, (Finset.mem_filter.mp hm).2⟩
    · intro m _; rfl
    · intro m _; rfl
  rw [hc]
  refine Nat.card_le_card_of_injective
    (fun m => (⟨fibreHom pi (fixes pi hpi M hM) i m.1, hP m.1 m.2⟩ : {σ // P σ})) ?_
  intro m n hmn
  exact Subtype.ext (eq_of_agree pi hpi M O hM hout i y hO m.1 n.1 m.2 n.2 (congrArg Subtype.val hmn))

include hpi hM hout in
theorem cent_le_factorial (a : ℕ) (hsize : Nat.card {ω : Ω // pi ω = i} = a) (y : H)
    (hO : ∀ x ∈ O, ∃ k : ℤ, y ^ k • i = x) : cent M y ≤ a.factorial := by
  refine cent_le_of_set pi hpi M O hM hout i _ y hO (fun _ => True) (fun _ _ => trivial) ?_
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), Nat.card_perm, hsize]

include hpi hM hout in
/-- Two swapped blocks: the average over a coset is at most `(a! + e)/2`, or `M` acts faithfully on one
block. -/
theorem cosetBound_swap (a c e w : ℕ) (hc : LocalBound a c) (he : CentralizerBound a e)
    (hcw : c ≤ w) (haw : a.factorial + e ≤ 2 * w) (hsize : Nat.card {ω : Ω // pi ω = i} = a)
    (x : H) (hxi : x • x • i = i) (hO : ∀ z ∈ O, z = i ∨ z = x • i) : CosetBound M x w := by
  set ρ := fibreHom pi (fixes pi hpi M hM) i
  by_cases hinj : Function.Injective ρ
  · exact (cosetBound_class M x).mono
      ((class_card_le_of_injective ρ hinj c (fun L => hc _ hsize L)).trans hcw)
  · obtain ⟨m, hm1, hm⟩ : ∃ m : M, ρ m = 1 ∧ m ≠ 1 := by
      by_contra hno
      push Not at hno
      exact hinj ((injective_iff_map_eq_one ρ).mpr hno)
    have hmi : ∀ ω : Ω, pi ω = i → (m : H) • ω = ω := by
      intro ω hω
      have h0 := DFunLike.congr_fun hm1 (⟨ω, hω⟩ : {ω : Ω // pi ω = i})
      exact congrArg Subtype.val h0
    have hX : ∀ y ∈ coset M x, ∀ z : X, y • z = x • z := by
      intro y hy z
      have h := hM _ (mem_coset.mp hy) z
      calc y • z = x • (x⁻¹ * y) • z := by rw [smul_smul, mul_inv_cancel_left]
        _ = x • z := by rw [h]
    have hOy : ∀ y ∈ coset M x, ∀ z ∈ O, ∃ k : ℤ, y ^ k • i = z := by
      intro y hy z hz
      rcases hO z hz with h | h
      · exact ⟨0, by rw [zpow_zero, one_smul, h]⟩
      · exact ⟨1, by rw [zpow_one, hX y hy, h]⟩
    have hsq : ∀ y ∈ coset M x, ∀ ω : Ω, pi ω = i → pi (y • y • ω) = i := by
      intro y hy ω hω
      rw [hpi, hpi, hω, hX y hy, hX y hy, hxi]
    have hsmall : ∀ y ∈ coset M x, (∃ ω : Ω, pi ω = i ∧ y • y • ω ≠ ω) → cent M y ≤ e := by
      rintro y hy ⟨ω, hω, hne⟩
      have hinj2 : Function.Injective
          (fun η : {ω : Ω // pi ω = i} => (⟨y • y • η.1, hsq y hy _ η.2⟩ : {ω : Ω // pi ω = i})) := by
        intro η θ h
        exact Subtype.ext ((MulAction.injective y) ((MulAction.injective y) (congrArg Subtype.val h)))
      let u : Equiv.Perm {ω : Ω // pi ω = i} := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj2)
      have hu : u ≠ 1 := by
        intro h
        have h0 := DFunLike.congr_fun h (⟨ω, hω⟩ : {ω : Ω // pi ω = i})
        exact hne (congrArg Subtype.val h0)
      refine cent_le_of_set pi hpi M O hM hout i e y (hOy y hy) (fun σ => Commute u σ) ?_
        (he _ hsize u hu)
      intro n hn
      refine Equiv.ext fun η => Subtype.ext ?_
      change y • y • (n : H) • η.1 = (n : H) • y • y • η.1
      have h1 : y * (n : H) = n * y := hn.eq
      rw [smul_smul y (n : H), h1, mul_smul, smul_smul y (n : H), h1, mul_smul]
    have hpair : ∀ y ∈ coset M x, cent M y + cent M (y * m) ≤ 2 * w := by
      intro y hy
      have hy' : y * m ∈ coset M x := by
        refine mem_coset.mpr ?_
        rw [← mul_assoc]
        exact M.mul_mem (mem_coset.mp hy) m.2
      have f1 := cent_le_factorial pi hpi M O hM hout i a hsize y (hOy y hy)
      have f2 := cent_le_factorial pi hpi M O hM hout i a hsize (y * m) (hOy _ hy')
      by_cases h1 : ∃ ω : Ω, pi ω = i ∧ y • y • ω ≠ ω
      · have := hsmall y hy h1; omega
      by_cases h2 : ∃ ω : Ω, pi ω = i ∧ (y * m) • (y * m) • ω ≠ ω
      · have := hsmall _ hy' h2; omega
      exfalso
      push Not at h1 h2
      apply hm
      refine Subtype.ext (eq_of_smul_eq_smul (α := Ω) fun ω => ?_)
      change (m : H) • ω = (1 : H) • ω
      rw [one_smul]
      by_cases hω : pi ω ∈ O
      · rcases hO _ hω with h | h
        · exact hmi ω h
        · have hb : pi (y • ω) = i := by rw [hpi, h, hX y hy, hxi]
          have e2 := h2 (y • ω) hb
          rw [mul_smul, mul_smul, hmi _ hb] at e2
          have e1 := h1 (y • ω) hb
          have e3 : y • (m : H) • y • y • ω = y • y • y • ω := e2.trans e1.symm
          have e4 := (MulAction.injective y) e3
          have e5 : y • y • ω = ω := (MulAction.injective y) e1
          rwa [e5] at e4
      · exact hout m m.2 ω hω
    have hshift : ∑ y ∈ coset M x, cent M (y * m) = ∑ y ∈ coset M x, cent M y := by
      refine Finset.sum_bij' (fun y _ => y * m) (fun y _ => y * (m : H)⁻¹) ?_ ?_ ?_ ?_ ?_
      · intro y hy
        exact mem_coset.mpr (by rw [← mul_assoc]; exact M.mul_mem (mem_coset.mp hy) m.2)
      · intro y hy
        exact mem_coset.mpr (by rw [← mul_assoc]; exact M.mul_mem (mem_coset.mp hy) (M.inv_mem m.2))
      · intro y _; simp
      · intro y _; simp
      · intro y _; rfl
    have hsum := Finset.sum_le_card_nsmul (coset M x) (fun y => cent M y + cent M (y * m)) (2 * w) hpair
    rw [Finset.sum_add_distrib, hshift, card_coset, smul_eq_mul] at hsum
    unfold CosetBound
    have : Nat.card M * (2 * w) = 2 * (w * Nat.card M) := by ring
    omega

end Cycle

end SymmetricSubgroupAsymptotics.BlockCosetClassBound
