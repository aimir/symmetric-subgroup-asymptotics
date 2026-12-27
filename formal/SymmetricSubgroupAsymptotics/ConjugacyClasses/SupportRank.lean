module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ProfileSymmetryAction
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.FixedPointFreeSubspaces

@[expose] public section

/-!
# A symmetry moving many blocks has a large rank

The support of a profile symmetry consists of the occurrences it moves, and of the occurrences
it fixes on which its local linear map is not the identity. If every local quotient is nonzero,
the rank of `ρ - 1` is at least half the support (`card_profileSupport_le_two_mul_rank`), where
`ρ` is the block-monomial linear map of the symmetry.

On a cycle of the occurrence permutation, a fixed vector of `ρ` is determined by its value at the
first occurrence of the cycle, so a fixed vector vanishing at the first occurrences vanishes on
the whole cycle. The occurrences other than the first ones in their cycles are at least half of
the moved occurrences, and each of them, together with one non-fixed vector on each nontrivial
fixed occurrence, gives an independent direction outside the fixed space.
-/

set_option autoImplicit false
noncomputable section

namespace SymmetricSubgroupAsymptotics

local instance supportRankPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

open Module

variable {ι : Type*} {Ω : ι → Type*} {m : ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}
  (Q : LocalBinaryQuotients U)

/-- The occurrences of a profile. -/
abbrev ProfileOccurrence (m : ι → ℕ) := Σ i, Fin (m i)

/-- The permutation of the occurrences of a profile symmetry. -/
def occurrencePerm (c : OrbitProfileCoordinates Ω m U) : Equiv.Perm (ProfileOccurrence m) :=
  Equiv.sigmaCongrRight c.1

@[simp] theorem occurrencePerm_apply (c : OrbitProfileCoordinates Ω m U) (x : ProfileOccurrence m) :
    occurrencePerm c x = ⟨x.1, c.1 x.1 x.2⟩ := rfl

section Support

variable [Fintype ι] [DecidableEq ι]

open Classical in
/-- The occurrences moved by a symmetry. -/
def movedOccurrences (c : OrbitProfileCoordinates Ω m U) : Finset (ProfileOccurrence m) :=
  Finset.univ.filter fun x ↦ occurrencePerm c x ≠ x

open Classical in
/-- The occurrences fixed by a symmetry on which its local linear map is not the identity. -/
def nontrivialFixedOccurrences (c : OrbitProfileCoordinates Ω m U) :
    Finset (ProfileOccurrence m) :=
  Finset.univ.filter fun x ↦
    occurrencePerm c x = x ∧ localConjLinear Q x.1 (c.2 x.1 x.2) ≠ LinearMap.id

/-- The support of a symmetry. -/
def profileSupport (c : OrbitProfileCoordinates Ω m U) : Finset (ProfileOccurrence m) :=
  movedOccurrences c ∪ nontrivialFixedOccurrences Q c

/-- An injective key on the occurrences. -/
def occurrenceKey (x : ProfileOccurrence m) : ℕ :=
  (Fintype.equivFin (ProfileOccurrence m) x : ℕ)

theorem occurrenceKey_injective : Function.Injective (occurrenceKey (m := m)) := by
  intro x y h
  exact (Fintype.equivFin _).injective (Fin.ext h)

open Classical in
/-- The moved occurrences that come first in their cycles. -/
def cycleFirsts (c : OrbitProfileCoordinates Ω m U) : Finset (ProfileOccurrence m) :=
  (movedOccurrences c).filter fun x ↦
    ∀ k : ℕ, occurrenceKey x ≤ occurrenceKey ((occurrencePerm c ^ k) x)

open Classical in
/-- The moved occurrences that do not come first in their cycles. -/
def cycleLaters (c : OrbitProfileCoordinates Ω m U) : Finset (ProfileOccurrence m) :=
  (movedOccurrences c).filter fun x ↦
    ¬ ∀ k : ℕ, occurrenceKey x ≤ occurrenceKey ((occurrencePerm c ^ k) x)

theorem mem_movedOccurrences {c : OrbitProfileCoordinates Ω m U} {x : ProfileOccurrence m} :
    x ∈ movedOccurrences c ↔ occurrencePerm c x ≠ x := by
  rw [movedOccurrences, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

theorem mem_nontrivialFixedOccurrences {c : OrbitProfileCoordinates Ω m U}
    {x : ProfileOccurrence m} :
    x ∈ nontrivialFixedOccurrences Q c ↔
      occurrencePerm c x = x ∧ localConjLinear Q x.1 (c.2 x.1 x.2) ≠ LinearMap.id := by
  classical
  rw [nontrivialFixedOccurrences, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- Every moved occurrence is reached from the first occurrence of its cycle. -/
theorem exists_cycleFirst (c : OrbitProfileCoordinates Ω m U) {x : ProfileOccurrence m}
    (hx : x ∈ movedOccurrences c) :
    ∃ y ∈ cycleFirsts c, ∃ k : ℕ, (occurrencePerm c ^ k) y = x := by
  classical
  have hN : 0 < orderOf (occurrencePerm c) := orderOf_pos _
  obtain ⟨y, hyO, hmin⟩ := ((Finset.range (orderOf (occurrencePerm c))).image
      fun k ↦ (occurrencePerm c ^ k) x).exists_min_image occurrenceKey
    ⟨x, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hN, by simp⟩⟩
  obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.mp hyO
  have hk₀N : k₀ < orderOf (occurrencePerm c) := Finset.mem_range.mp hk₀
  have hback : (occurrencePerm c ^ (orderOf (occurrencePerm c) - k₀))
      ((occurrencePerm c ^ k₀) x) = x := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hk₀N.le, pow_orderOf_eq_one]
    rfl
  refine ⟨(occurrencePerm c ^ k₀) x, ?_, orderOf (occurrencePerm c) - k₀, hback⟩
  rw [cycleFirsts, Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rw [mem_movedOccurrences]
    intro hfix
    have hpow : ∀ j : ℕ, (occurrencePerm c ^ j) ((occurrencePerm c ^ k₀) x) =
        (occurrencePerm c ^ k₀) x := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
    have hx' : (occurrencePerm c ^ k₀) x = x :=
      (hpow (orderOf (occurrencePerm c) - k₀)).symm.trans hback
    rw [mem_movedOccurrences] at hx
    apply hx
    calc
      occurrencePerm c x = occurrencePerm c ((occurrencePerm c ^ k₀) x) := by rw [hx']
      _ = (occurrencePerm c ^ k₀) x := hfix
      _ = x := hx'
  · intro k
    apply hmin
    refine Finset.mem_image.mpr ⟨(k + k₀) % orderOf (occurrencePerm c),
      Finset.mem_range.mpr (Nat.mod_lt _ hN), ?_⟩
    rw [pow_mod_orderOf, pow_add, Equiv.Perm.mul_apply]

/-- At most half of the moved occurrences come first in their cycles. -/
theorem card_movedOccurrences_le (c : OrbitProfileCoordinates Ω m U) :
    (movedOccurrences c).card ≤ 2 * (cycleLaters c).card := by
  classical
  have hsplit : (movedOccurrences c).card = (cycleFirsts c).card + (cycleLaters c).card := by
    rw [cycleFirsts, cycleLaters]
    exact (Finset.card_filter_add_card_filter_not _).symm
  have hle : (cycleFirsts c).card ≤ (cycleLaters c).card := by
    refine Finset.card_le_card_of_injOn (occurrencePerm c) ?_
      (fun x _ y _ h ↦ (occurrencePerm c).injective h)
    intro y hy
    rw [Finset.mem_coe, cycleFirsts, Finset.mem_filter] at hy
    obtain ⟨hmoved, hfirst⟩ := hy
    have hmoved' := mem_movedOccurrences.mp hmoved
    rw [Finset.mem_coe, cycleLaters, Finset.mem_filter]
    refine ⟨mem_movedOccurrences.mpr fun h ↦ hmoved' ((occurrencePerm c).injective h), ?_⟩
    intro hσfirst
    have hN : 0 < orderOf (occurrencePerm c) := orderOf_pos _
    have hback : (occurrencePerm c ^ (orderOf (occurrencePerm c) - 1)) (occurrencePerm c y) = y := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hN, pow_orderOf_eq_one]
      rfl
    have h1 := hσfirst (orderOf (occurrencePerm c) - 1)
    rw [hback] at h1
    have h2 := hfirst 1
    rw [pow_one] at h2
    exact hmoved' (occurrenceKey_injective (le_antisymm h1 h2))
  omega

end Support

section Rank

variable [Fintype ι] [DecidableEq ι]

/-- The fixed space of the linear map of a symmetry. -/
abbrev profileFixedSpace (c : OrbitProfileCoordinates Ω m U) :
    Submodule (ZMod 2) (ProfileSpace m Q) :=
  LinearMap.ker (profileLinear Q c - LinearMap.id)

theorem mem_profileFixedSpace {c : OrbitProfileCoordinates Ω m U} {v : ProfileSpace m Q} :
    v ∈ profileFixedSpace Q c ↔ profileLinear Q c v = v := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- A fixed vector at a moved occurrence's image is the local map of its value. -/
theorem fixed_apply_occurrencePerm {c : OrbitProfileCoordinates Ω m U} {v : ProfileSpace m Q}
    (hv : v ∈ profileFixedSpace Q c) (y : ProfileOccurrence m) :
    v (occurrencePerm c y).1 (occurrencePerm c y).2 =
      localConjLinear Q y.1 (c.2 y.1 y.2) (v y.1 y.2) := by
  have h := congrFun (congrFun ((mem_profileFixedSpace Q).mp hv) y.1) (c.1 y.1 y.2)
  rw [profileLinear_apply] at h
  exact h.symm

/-- At an occurrence fixed by the symmetry, a fixed vector is fixed by the local map. -/
theorem fixed_apply_of_fixedOccurrence {c : OrbitProfileCoordinates Ω m U}
    {v : ProfileSpace m Q} (hv : v ∈ profileFixedSpace Q c) {x : ProfileOccurrence m}
    (hx : occurrencePerm c x = x) :
    localConjLinear Q x.1 (c.2 x.1 x.2) (v x.1 x.2) = v x.1 x.2 := by
  obtain ⟨i, j⟩ := x
  have hc : c.1 i j = j := by
    have h := hx
    simp only [occurrencePerm_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
    exact h
  have h1 := congrFun (congrFun ((mem_profileFixedSpace Q).mp hv) i) j
  have h2 := profileLinear_apply Q c v i j
  rw [hc] at h2
  exact h2.symm.trans h1

/-- A fixed vector vanishing at an occurrence vanishes along its forward orbit. -/
theorem fixed_vanish_pow {c : OrbitProfileCoordinates Ω m U} {v : ProfileSpace m Q}
    (hv : v ∈ profileFixedSpace Q c) {y : ProfileOccurrence m} (hy : v y.1 y.2 = 0) (k : ℕ) :
    v ((occurrencePerm c ^ k) y).1 ((occurrencePerm c ^ k) y).2 = 0 := by
  suffices h : ∀ k : ℕ, ∀ z : ProfileOccurrence m, (occurrencePerm c ^ k) y = z → v z.1 z.2 = 0 from
    h k _ rfl
  intro k
  induction k with
  | zero =>
    intro z hz
    rw [pow_zero, Equiv.Perm.one_apply] at hz
    subst hz
    exact hy
  | succ k ih =>
    intro z hz
    rw [pow_succ', Equiv.Perm.mul_apply] at hz
    subst hz
    rw [fixed_apply_occurrencePerm Q hv, ih _ rfl, map_zero]
    rfl

variable (hrank : ∀ i, 1 ≤ Q.rank i)

/-- The first basis vector of a local quotient. -/
def localUnit (i : ι) : Fin (Q.rank i) → ZMod 2 :=
  Pi.single (⟨0, hrank i⟩ : Fin (Q.rank i)) 1

theorem localUnit_ne_zero (i : ι) : localUnit Q hrank i ≠ 0 := by
  intro h
  have := congrFun h ⟨0, hrank i⟩
  simp [localUnit] at this

/-- A vector moved by the local map, on each nontrivial fixed occurrence. -/
def movedVector (c : OrbitProfileCoordinates Ω m U) (x : ProfileOccurrence m) :
    Fin (Q.rank x.1) → ZMod 2 := by
  classical
  exact if h : localConjLinear Q x.1 (c.2 x.1 x.2) ≠ LinearMap.id then
      Classical.choose (not_forall.mp fun hall ↦ h (LinearMap.ext hall))
    else 0

theorem movedVector_spec (c : OrbitProfileCoordinates Ω m U) {x : ProfileOccurrence m}
    (hx : localConjLinear Q x.1 (c.2 x.1 x.2) ≠ LinearMap.id) :
    localConjLinear Q x.1 (c.2 x.1 x.2) (movedVector Q c x) ≠ movedVector Q c x := by
  classical
  unfold movedVector
  rw [dif_pos hx]
  exact Classical.choose_spec (not_forall.mp fun hall ↦ hx (LinearMap.ext hall))

open Classical in
/-- The independent directions: the local unit on each later occurrence of a cycle and the
moved vector on each nontrivial fixed occurrence. -/
def supportVectors (c : OrbitProfileCoordinates Ω m U) :
    ((cycleLaters c → ZMod 2) × (nontrivialFixedOccurrences Q c → ZMod 2)) →ₗ[ZMod 2]
      ProfileSpace m Q where
  toFun γ i j :=
    if h : (⟨i, j⟩ : ProfileOccurrence m) ∈ cycleLaters c then γ.1 ⟨_, h⟩ • localUnit Q hrank i
    else if h' : (⟨i, j⟩ : ProfileOccurrence m) ∈ nontrivialFixedOccurrences Q c then
      γ.2 ⟨_, h'⟩ • movedVector Q c ⟨i, j⟩
    else 0
  map_add' γ δ := by
    funext i j
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    split_ifs <;> simp [add_smul]
  map_smul' a γ := by
    funext i j
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [mul_smul]

theorem supportVectors_apply_laters (c : OrbitProfileCoordinates Ω m U) (γ)
    {x : ProfileOccurrence m} (hx : x ∈ cycleLaters c) :
    supportVectors Q hrank c γ x.1 x.2 = γ.1 ⟨x, hx⟩ • localUnit Q hrank x.1 := by
  classical
  obtain ⟨i, j⟩ := x
  simp [supportVectors, hx]

theorem supportVectors_apply_fixed (c : OrbitProfileCoordinates Ω m U) (γ)
    {x : ProfileOccurrence m} (hx : x ∈ nontrivialFixedOccurrences Q c) :
    supportVectors Q hrank c γ x.1 x.2 = γ.2 ⟨x, hx⟩ • movedVector Q c x := by
  classical
  have hx' : x ∉ cycleLaters c := by
    intro h
    rw [cycleLaters, Finset.mem_filter, mem_movedOccurrences] at h
    rw [mem_nontrivialFixedOccurrences] at hx
    exact h.1 hx.1
  obtain ⟨i, j⟩ := x
  simp [supportVectors, hx', hx]

theorem supportVectors_apply_other (c : OrbitProfileCoordinates Ω m U) (γ)
    {x : ProfileOccurrence m} (h₁ : x ∉ cycleLaters c)
    (h₂ : x ∉ nontrivialFixedOccurrences Q c) :
    supportVectors Q hrank c γ x.1 x.2 = 0 := by
  classical
  obtain ⟨i, j⟩ := x
  simp [supportVectors, h₁, h₂]

/-- No nonzero combination of the independent directions is fixed. -/
theorem supportVectors_fixed_eq_zero (c : OrbitProfileCoordinates Ω m U) (γ)
    (hγ : supportVectors Q hrank c γ ∈ profileFixedSpace Q c) : γ = 0 := by
  classical
  -- Outside the later occurrences of the cycles, the vector vanishes.
  have hfirst : ∀ x : ProfileOccurrence m, x ∉ cycleLaters c →
      supportVectors Q hrank c γ x.1 x.2 = 0 := by
    intro x hx
    by_cases hnf : x ∈ nontrivialFixedOccurrences Q c
    · have hnf' := (mem_nontrivialFixedOccurrences Q).mp hnf
      have hfix := fixed_apply_of_fixedOccurrence Q hγ hnf'.1
      rw [supportVectors_apply_fixed Q hrank c γ hnf] at hfix
      have hz : γ.2 ⟨x, hnf⟩ = 0 ∨ γ.2 ⟨x, hnf⟩ = 1 := by
        have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        exact h _
      rcases hz with hz | hz
      · rw [supportVectors_apply_fixed Q hrank c γ hnf, hz, zero_smul]
      · rw [hz, one_smul] at hfix
        exact absurd hfix (movedVector_spec Q c hnf'.2)
    · exact supportVectors_apply_other Q hrank c γ hx hnf
  -- Along each cycle, the vector vanishes.
  have hall : ∀ x : ProfileOccurrence m, supportVectors Q hrank c γ x.1 x.2 = 0 := by
    intro x
    by_cases hx : x ∈ cycleLaters c
    · have hmoved : x ∈ movedOccurrences c := (Finset.mem_filter.mp hx).1
      obtain ⟨y, hy, k, rfl⟩ := exists_cycleFirst c hmoved
      have hy' : y ∉ cycleLaters c := by
        intro h
        exact (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp hy).2
      exact fixed_vanish_pow Q hγ (hfirst y hy') k
    · exact hfirst x hx
  ext x
  · have h := hall x.1
    rw [supportVectors_apply_laters Q hrank c γ x.2, smul_eq_zero] at h
    rcases h with h | h
    · exact h
    · exact absurd h (localUnit_ne_zero Q hrank _)
  · have hx := x.2
    have h := hall x.1
    rw [supportVectors_apply_fixed Q hrank c γ hx, smul_eq_zero] at h
    rcases h with h | h
    · exact h
    · have hx' := hx
      rw [mem_nontrivialFixedOccurrences] at hx'
      exact absurd (by rw [h, map_zero]) (movedVector_spec Q c hx'.2)

include hrank in
/-- The fixed space and the independent directions fit in the whole space. -/
theorem finrank_fixed_add_card_le [Finite (ProfileSpace m Q)]
    (c : OrbitProfileCoordinates Ω m U) :
    finrank (ZMod 2) (profileFixedSpace Q c) + (cycleLaters c).card +
        (nontrivialFixedOccurrences Q c).card ≤ finrank (ZMod 2) (ProfileSpace m Q) := by
  classical
  set F := profileFixedSpace Q c
  set L := cycleLaters c
  set NF := nontrivialFixedOccurrences Q c
  let Φ : F × ((L → ZMod 2) × (NF → ZMod 2)) → ProfileSpace m Q :=
    fun p ↦ (p.1 : ProfileSpace m Q) + supportVectors Q hrank c p.2
  have hΦ : Function.Injective Φ := by
    rintro ⟨f₁, γ₁⟩ ⟨f₂, γ₂⟩ h
    have hsub : supportVectors Q hrank c (γ₁ - γ₂) = (f₂ : ProfileSpace m Q) - f₁ := by
      rw [map_sub]
      have h' : (f₁ : ProfileSpace m Q) + supportVectors Q hrank c γ₁ =
          f₂ + supportVectors Q hrank c γ₂ := h
      rw [sub_eq_sub_iff_add_eq_add, add_comm (supportVectors Q hrank c γ₁) f₁, h']
    have hmem : supportVectors Q hrank c (γ₁ - γ₂) ∈ F := by
      rw [hsub]
      exact F.sub_mem f₂.2 f₁.2
    have hγ : γ₁ = γ₂ := sub_eq_zero.mp (supportVectors_fixed_eq_zero Q hrank c _ hmem)
    subst hγ
    have hf : f₁ = f₂ := by
      apply Subtype.ext
      rw [sub_self, map_zero] at hsub
      exact (sub_eq_zero.mp hsub.symm).symm
    rw [hf]
  have hcard := Nat.card_le_card_of_injective Φ hΦ
  rw [Nat.card_prod, Nat.card_prod, card_submodule_eq_pow, Nat.card_fun, Nat.card_fun,
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := ProfileSpace m Q), Nat.card_zmod,
    Nat.card_eq_finsetCard, Nat.card_eq_finsetCard, ← pow_add, ← pow_add] at hcard
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard
  omega

include hrank in
/-- The support of a symmetry is at most twice the rank of `ρ - 1`. -/
theorem card_profileSupport_le_two_mul_rank [Finite (ProfileSpace m Q)]
    (c : OrbitProfileCoordinates Ω m U) :
    (profileSupport Q c).card ≤
      2 * (finrank (ZMod 2) (ProfileSpace m Q) - finrank (ZMod 2) (profileFixedSpace Q c)) := by
  have h1 := finrank_fixed_add_card_le Q hrank c
  have h2 := card_movedOccurrences_le c
  have h3 := Finset.card_union_le (movedOccurrences c) (nontrivialFixedOccurrences Q c)
  unfold profileSupport
  omega

end Rank

end SymmetricSubgroupAsymptotics
