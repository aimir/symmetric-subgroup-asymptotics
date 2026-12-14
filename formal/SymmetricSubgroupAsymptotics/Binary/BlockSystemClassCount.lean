import SymmetricSubgroupAsymptotics.GroupTheory.BlockCosetClassBound

/-! The class number of a faithful group with blocks of size `a`: with `T` the group of block
permutations and `b` blocks, `k(A)·|T| ≤ c^b + (k(T)·|T| - 1)·B`. -/
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BlockSystemClassCount
open CommutingCosetCount BlockCosetClassBound

/-- The elements that map the set `O` of blocks to itself. -/
def keep {A X : Type} [Group A] [MulAction A X] (O : Set X) : Subgroup A where
  carrier := {h | ∀ x, h • x ∈ O ↔ x ∈ O}
  mul_mem' {g h} hg hh x := by rw [mul_smul]; exact (hg _).trans (hh x)
  one_mem' x := by rw [one_smul]
  inv_mem' {g} hg x := by rw [← hg (g⁻¹ • x), smul_inv_smul]

variable {A Ω X : Type} [Group A] [Fintype A] [Finite Ω] [Fintype X] [MulAction A Ω]
  [FaithfulSMul A Ω] [MulAction A X] (pi : Ω → X) (hpi : ∀ (g : A) (ω : Ω), pi (g • ω) = g • pi ω)

/-- The points in the blocks outside `O`. -/
def outside (O : Set X) : SubMulAction (keep (A := A) O) Ω where
  carrier := {ω | pi ω ∉ O}
  smul_mem' h ω hω hh := hω ((h.2 (pi ω)).mp (by
    have e : pi (h • ω) = (h : A) • pi ω := hpi h ω
    rwa [e] at hh))

include hpi in
/-- An element that moves the block `i` contributes at most `c^(b-2)·w`, or `c^(b-l)·a!` if its cycle
through `i` has length `l ≥ 3`. -/
theorem cosetBound_of_moves (a c e w B : ℕ) (hc : LocalBound a c) (he : CentralizerBound a e)
    (hcw : c ≤ w) (haw : a.factorial + e ≤ 2 * w) (hsize : ∀ x, Nat.card {ω : Ω // pi ω = x} = a)
    (hB2 : w * c ^ (Fintype.card X - 2) ≤ B)
    (hB3 : ∀ l, 3 ≤ l → l ≤ Fintype.card X → a.factorial * c ^ (Fintype.card X - l) ≤ B)
    (N : Subgroup A) (hN : ∀ n ∈ N, ∀ x : X, n • x = x) (g : A) (i : X) (hgi : g • i ≠ i) :
    CosetBound N g B := by
  set O : Set X := {x | ∃ k : ℤ, g ^ k • i = x} with hOdef
  have hiO : i ∈ O := ⟨0, by rw [zpow_zero, one_smul]⟩
  have hgO : g • i ∈ O := ⟨1, by rw [zpow_one]⟩
  have hNH : N ≤ keep O := fun n hn x => by rw [hN n hn x]
  have hgH : g ∈ keep (A := A) O := by
    intro x
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨-1 + k, ?_⟩
      rw [zpow_add, mul_smul, hk, zpow_neg_one, inv_smul_smul]
    · rintro ⟨k, hk⟩
      refine ⟨1 + k, ?_⟩
      rw [zpow_add, mul_smul, hk, zpow_one]
  refine cosetBound_of_subgroup (keep O) N hNH ⟨g, hgH⟩ B ?_
  let H := keep (A := A) O
  let Ω' := outside (A := A) pi hpi O
  let φ : H →* Equiv.Perm Ω' := MulAction.toPermHom H Ω'
  let x₀ : H := ⟨g, hgH⟩
  letI : Fintype Ω' := Fintype.ofFinite _
  have hHfaith : FaithfulSMul H Ω := ⟨fun {m n} h =>
    Subtype.ext (eq_of_smul_eq_smul (α := Ω) fun ω => h ω)⟩
  have hpiH : ∀ (h : H) (ω : Ω), pi (h • ω) = h • pi ω := fun h ω => hpi h ω
  have hMfix : ∀ m ∈ (N.subgroupOf H) ⊓ φ.ker, ∀ x : X, m • x = x := fun m hm x => hN m.1 hm.1 x
  have hMout : ∀ m ∈ (N.subgroupOf H) ⊓ φ.ker, ∀ ω : Ω, pi ω ∉ O → m • ω = ω := by
    intro m hm ω hω
    have h1 : φ m = 1 := hm.2
    have h2 := DFunLike.congr_fun h1 (⟨ω, hω⟩ : Ω')
    exact congrArg Subtype.val h2
  have hyX : ∀ y ∈ coset (N.subgroupOf H) x₀, ∀ z : X, y • z = x₀ • z := by
    intro y hy z
    have h0 : x₀⁻¹ * y ∈ N.subgroupOf H := mem_coset.mp hy
    have h : (x₀⁻¹ * y) • z = z := hN _ h0 z
    calc y • z = x₀ • (x₀⁻¹ * y) • z := by rw [smul_smul, mul_inv_cancel_left]
      _ = x₀ • z := by rw [h]
  have hypow : ∀ y ∈ coset (N.subgroupOf H) x₀, ∀ z ∈ O, ∃ k : ℤ, y ^ k • i = z := by
    intro y hy z hz
    obtain ⟨k, hk⟩ := hz
    refine ⟨k, ?_⟩
    have hperm : MulAction.toPermHom H X y = MulAction.toPermHom H X x₀ :=
      Equiv.ext fun z => hyX y hy z
    have h1 : MulAction.toPermHom H X (y ^ k) = MulAction.toPermHom H X (x₀ ^ k) := by
      rw [map_zpow, map_zpow, hperm]
    have h2 : y ^ k • i = x₀ ^ k • i := DFunLike.congr_fun h1 i
    rw [h2, ← hk]
    change ((x₀ ^ k : H) : A) • i = g ^ k • i
    rw [Subgroup.coe_zpow]
  -- the image on the outside blocks
  have hout : CosetBound ((N.subgroupOf H).map φ) (φ x₀) (c ^ Fintype.card {x : X // x ∉ O}) := by
    refine (cosetBound_class _ _).mono ?_
    let pi' : Ω' → {x : X // x ∉ O} := fun ω => ⟨pi ω.1, ω.2⟩
    refine class_card_le_pow_of_fixes_fibres (L := (N.subgroupOf H).map φ) pi' ?_ a c hc ?_
    · rintro ⟨_, n, hn, rfl⟩ ω
      refine Subtype.ext ?_
      change pi ((n : A) • ω.1) = pi ω.1
      rw [hpi]
      exact hN _ hn _
    · intro x
      rw [← hsize x.1]
      refine Nat.card_congr ⟨fun ω => ⟨ω.1.1, congrArg Subtype.val ω.2⟩,
        fun ω => ⟨⟨ω.1, by change pi ω.1 ∉ O; rw [ω.2]; exact x.2⟩, Subtype.ext ω.2⟩, ?_, ?_⟩
      · intro ω; rfl
      · intro ω; rfl
  have hcard : Fintype.card {x : X // x ∉ O} = Fintype.card X - Fintype.card {x : X // x ∈ O} :=
    Fintype.card_subtype_compl _
  have hle : Fintype.card {x : X // x ∈ O} ≤ Fintype.card X := Fintype.card_subtype_le _
  have htwo : 2 ≤ Fintype.card {x : X // x ∈ O} := by
    have : Nontrivial {x : X // x ∈ O} := ⟨⟨⟨i, hiO⟩, ⟨g • i, hgO⟩, fun h => hgi (congrArg Subtype.val h).symm⟩⟩
    exact Fintype.one_lt_card
  by_cases h2 : Fintype.card {x : X // x ∈ O} = 2
  · have hall : ∀ z ∈ O, z = i ∨ z = g • i := by
      intro z hz
      by_contra hno
      push Not at hno
      have h3 : ({⟨i, hiO⟩, ⟨g • i, hgO⟩, ⟨z, hz⟩} : Finset {x : X // x ∈ O}).card = 3 := by
        refine Finset.card_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩
        · exact fun h => hgi (congrArg Subtype.val h).symm
        · exact fun h => hno.1 (congrArg Subtype.val h).symm
        · exact fun h => hno.2 (congrArg Subtype.val h).symm
      have := Finset.card_le_univ ({⟨i, hiO⟩, ⟨g • i, hgO⟩, ⟨z, hz⟩} : Finset {x : X // x ∈ O})
      omega
    have hggi : g • g • i = i := by
      have hmem : g • g • i ∈ O := ⟨1 + 1, by rw [zpow_add, zpow_one, mul_smul]⟩
      rcases hall _ hmem with h | h
      · exact h
      · exact absurd ((MulAction.injective g) h) hgi
    refine (cosetBound_mul φ (N.subgroupOf H) x₀ w _ ?_ hout).mono ?_
    · intro y hy
      have hy1 : ∀ z : X, y • z = g • z := fun z => hyX y hy z
      refine cosetBound_swap pi hpiH _ O hMfix hMout i a c e w hc he hcw haw (hsize i) y ?_ ?_
      · rw [hy1, hy1, hggi]
      · intro z hz; rw [hy1]; exact hall z hz
    · rw [hcard, h2]; exact hB2
  · refine (cosetBound_mul φ (N.subgroupOf H) x₀ a.factorial _ ?_ hout).mono ?_
    · intro y hy
      refine cosetBound_of_forall_cent_le fun z hz => ?_
      refine cent_le_factorial pi hpiH _ O hMfix hMout i a (hsize i) z (hypow z ?_)
      have h1 := (N.subgroupOf H).mul_mem (mem_coset.mp hy) (Subgroup.mem_inf.mp (mem_coset.mp hz)).1
      exact mem_coset.mpr (by simpa [mul_assoc] using h1)
    · rw [hcard]; exact hB3 _ (by omega) hle

/-- The group of block permutations. -/
abbrev Top (A X : Type) [Group A] [MulAction A X] : Subgroup (Equiv.Perm X) :=
  (MulAction.toPermHom A X).range

include hpi in
theorem class_card_mul_top_le (a c e w B : ℕ) (hc : LocalBound a c) (he : CentralizerBound a e)
    (hcw : c ≤ w) (haw : a.factorial + e ≤ 2 * w) (hsize : ∀ x, Nat.card {ω : Ω // pi ω = x} = a)
    (hB2 : w * c ^ (Fintype.card X - 2) ≤ B)
    (hB3 : ∀ l, 3 ≤ l → l ≤ Fintype.card X → a.factorial * c ^ (Fintype.card X - l) ≤ B) :
    Nat.card (ConjClasses A) * Nat.card (Top A X) ≤
      c ^ Fintype.card X + (Nat.card (ConjClasses (Top A X)) * Nat.card (Top A X) - 1) * B := by
  let π : A →* Top A X := (MulAction.toPermHom A X).rangeRestrict
  letI : Fintype (Top A X) := Fintype.ofFinite _
  have hker : ∀ n ∈ π.ker, ∀ x : X, n • x = x := by
    intro n hn x
    have h1 : π n = 1 := hn
    exact DFunLike.congr_fun (congrArg Subtype.val h1) x
  refine class_card_mul_top_le_two_levels π (MulAction.toPermHom A X).rangeRestrict_surjective _ B ?_ ?_
  · intro x _
    refine (cosetBound_class _ x).mono ?_
    haveI : FaithfulSMul π.ker Ω := ⟨fun {m n} h =>
      Subtype.ext (eq_of_smul_eq_smul (α := Ω) fun ω => h ω)⟩
    exact class_card_le_pow_of_fixes_fibres (L := π.ker) pi
      (fun n ω => (hpi n.1 ω).trans (hker n.1 n.2 _)) a c hc hsize
  · intro g hg
    obtain ⟨i, hi⟩ : ∃ i : X, g • i ≠ i := by
      by_contra hno
      push Not at hno
      exact hg (Subtype.ext (Equiv.ext hno))
    exact cosetBound_of_moves pi hpi a c e w B hc he hcw haw hsize hB2 hB3 π.ker hker g i hi

end SymmetricSubgroupAsymptotics.BlockSystemClassCount
