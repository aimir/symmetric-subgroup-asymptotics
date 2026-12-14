import SymmetricSubgroupAsymptotics.Primitive.StrongClassBoundSteps
import SymmetricSubgroupAsymptotics.GroupTheory.TransitiveBlockQuotient
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.GaronziMarotiIntransitiveReduction

/-! The induction for `8·k^3 ≤ 5^n`. Two cases stay as explicit hypotheses: primitive groups, and
blocks of size two or three permuted primitively in degree at least five. -/
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.StrongClassBoundInduction
open CommutingCosetCount BlockCosetClassBound BlockSystemClassCount SmallDegreeLocalBounds
open StrongClassBoundSteps BinaryBlockNoSwapCount

/-- The primitive case. -/
def PrimitiveCase : Prop :=
  ∀ (G Y : Type) [Group G] [Finite G] [Finite Y] [MulAction G Y] [FaithfulSMul G Y]
    [MulAction.IsPreprimitive G Y], 5 ≤ Nat.card Y →
    8 * Nat.card (ConjClasses G) ^ 3 ≤ 5 ^ Nat.card Y

/-- Blocks of size two or three, permuted primitively, at least five of them. -/
def SmallBlockCase : Prop :=
  ∀ (G Y X : Type) [Group G] [Fintype G] [Finite Y] [Fintype X] [MulAction G Y] [FaithfulSMul G Y]
    [MulAction G X] [MulAction.IsPreprimitive G X] (pi : Y → X) (a : ℕ),
    (∀ (g : G) (y : Y), pi (g • y) = g • pi y) → (∀ x, Nat.card {y : Y // pi y = x} = a) →
    (a = 2 ∨ a = 3) → 5 ≤ Fintype.card X →
    Strong (Fintype.card X) (Nat.card (ConjClasses (Top G X))) →
    8 * Nat.card (ConjClasses G) ^ 3 ≤ 5 ^ (a * Fintype.card X)

theorem top_preprimitive {A X : Type} [Group A] [MulAction A X] [MulAction.IsPreprimitive A X] :
    MulAction.IsPreprimitive (Top A X) X := by
  let f : X →ₑ[(MulAction.toPermHom A X).rangeRestrict] X :=
    { toFun := id
      map_smul' := fun _ _ => rfl }
  exact MulAction.IsPreprimitive.of_surjective (f := f) Function.surjective_id

/-- The weight of a permutation of four blocks of size two. -/
def weight {X : Type} [Fintype X] [DecidableEq X] (t : Equiv.Perm X) : ℕ :=
  if t.support.card = 0 then 16 else if t.support.card = 2 then 8 else 4

theorem weight_sum_fin : ∑ p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4),
    (if p.1 * p.2 = p.2 * p.1 then min (weight p.1) (weight p.2) else 0) ≤ 588 := by
  decide +kernel

theorem weight_conj {X : Type} [Fintype X] (e : X ≃ Fin 4) (t : Equiv.Perm X) :
    weight (e.permCongrHom t) = weight t := by
  have : t.support.card = (e.permCongrHom t).support.card := by
    refine Finset.card_bijective e e.bijective fun i => ?_
    rw [Equiv.Perm.mem_support, Equiv.Perm.mem_support]
    change t i ≠ i ↔ e (t (e.symm (e i))) ≠ e i
    rw [e.symm_apply_apply, e.injective.ne_iff]
  unfold weight
  rw [this]

theorem weight_sum_le {X : Type} [Fintype X] (hb : Fintype.card X = 4) (T : Subgroup (Equiv.Perm X))
    [Fintype T] : ∑ p ∈ Finset.univ.filter (fun p : T × T => Commute p.1 p.2),
      min (weight p.1.1) (weight p.2.1) ≤ 588 := by
  let e : X ≃ Fin 4 := Fintype.equivFinOfCardEq hb
  let j : T × T → Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) :=
    fun p => (e.permCongrHom p.1.1, e.permCongrHom p.2.1)
  have hj : Function.Injective j := by
    intro p q h
    exact Prod.ext (Subtype.ext (e.permCongrHom.injective (congrArg Prod.fst h)))
      (Subtype.ext (e.permCongrHom.injective (congrArg Prod.snd h)))
  have hc : ∀ p : T × T, Commute p.1 p.2 → (j p).1 * (j p).2 = (j p).2 * (j p).1 := by
    intro p hp
    have h1 : p.1.1 * p.2.1 = p.2.1 * p.1.1 := congrArg Subtype.val hp.eq
    have h2 := congrArg e.permCongrHom h1
    rwa [map_mul, map_mul] at h2
  let g : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) → ℕ := fun q =>
    if q.1 * q.2 = q.2 * q.1 then min (weight q.1) (weight q.2) else 0
  have h1 : ∀ p ∈ Finset.univ.filter (fun p : T × T => Commute p.1 p.2),
      min (weight p.1.1) (weight p.2.1) = g (j p) := by
    intro p hp
    have h2 := hc p (Finset.mem_filter.mp hp).2
    simp only [g]
    rw [if_pos h2]
    simp only [j]
    rw [weight_conj, weight_conj]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_image (f := g) fun p _ q _ h => hj h]
  exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans weight_sum_fin

section Binary
variable {A Ω X : Type} [Group A] [Fintype A] [Finite Ω] [Fintype X] [MulAction A Ω]
  [FaithfulSMul A Ω] [MulAction A X] (pi : Ω → X) (hpi : ∀ (g : A) (ω : Ω), pi (g • ω) = g • pi ω)

include hpi in
theorem binary_three_step [MulAction.IsPreprimitive A X]
    (hsize : ∀ x, Nat.card {ω : Ω // pi ω = x} = 2) (hb : Fintype.card X = 3)
    (ht : Nat.card (ConjClasses (Top A X)) ≤ 3) : 8 * Nat.card (ConjClasses A) ^ 3 ≤ 5 ^ 6 := by
  obtain ⟨x⟩ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hm := card_le_card_top (A := A) x
  suffices h : Nat.card (ConjClasses A) ≤ 12 from
    (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h 3)).trans (by decide)
  by_cases hs : ∃ t ∈ Top A X, t.IsSwap
  · obtain ⟨t, htT, hts⟩ := hs
    have htop := Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem top_preprimitive t hts htT
    have h6 : Nat.card (Top A X) = 6 := by
      rw [htop, Subgroup.card_top, Nat.card_perm, Nat.card_eq_fintype_card, hb]; rfl
    have main := class_card_mul_top_le pi hpi 2 2 2 2 4 localBound_two centralizerBound_two
      (by decide) (by decide) hsize (by rw [hb]; decide)
      (fun l h1 h2 => by rw [hb] at h2 ⊢; interval_cases l; decide)
    rw [hb] at main
    exact two_level_le main h6.ge (by decide) ht (by decide) (by decide) (by decide) (by decide)
  · push Not at hs
    have main := class_card_mul_top_le_no_swap pi hpi localBound_two hsize hs
    rw [hb] at main hm
    exact (two_level_le (K := 8) main hm (by decide) ht (by decide) (by decide) (by decide)
      (by decide)).trans (by decide)

include hpi in
theorem binary_four_step [MulAction.IsPreprimitive A X]
    (hsize : ∀ x, Nat.card {ω : Ω // pi ω = x} = 2) (hb : Fintype.card X = 4)
    (ht : Nat.card (ConjClasses (Top A X)) ≤ 5) : 8 * Nat.card (ConjClasses A) ^ 3 ≤ 5 ^ 8 := by
  obtain ⟨x⟩ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hm := card_le_card_top (A := A) x
  suffices h : Nat.card (ConjClasses A) ≤ 36 from
    (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h 3)).trans (by decide)
  by_cases hs : ∃ t ∈ Top A X, t.IsSwap
  · obtain ⟨t, htT, hts⟩ := hs
    have htop := Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem top_preprimitive t hts htT
    have h24 : Nat.card (Top A X) = 24 := by
      rw [htop, Subgroup.card_top, Nat.card_perm, Nat.card_eq_fintype_card, hb]; rfl
    let π : A →* Top A X := (MulAction.toPermHom A X).rangeRestrict
    let _ : Fintype (Top A X) := Fintype.ofFinite _
    have hker : ∀ n ∈ π.ker, ∀ x : X, n • x = x := by
      intro n hn x
      have h1 : π n = 1 := hn
      exact DFunLike.congr_fun (congrArg Subtype.val h1) x
    have hF : ∀ g : A, CosetBound π.ker g (weight (π g).1) := by
      intro g
      unfold weight
      split_ifs with h0 h2
      · refine (cosetBound_class _ g).mono ?_
        haveI : FaithfulSMul π.ker Ω := ⟨fun {m n} h =>
          Subtype.ext (eq_of_smul_eq_smul (α := Ω) fun ω => h ω)⟩
        have h := class_card_le_pow_of_fixes_fibres (L := π.ker) pi
          (fun n ω => (hpi n.1 ω).trans (hker n.1 n.2 _)) 2 2 localBound_two hsize
        rwa [hb] at h
      · obtain ⟨i, hi⟩ : ∃ i : X, g • i ≠ i := by
          by_contra hno
          push Not at hno
          exact h0 (Finset.card_eq_zero.mpr (Equiv.Perm.support_eq_empty_iff.mpr (Equiv.ext hno)))
        exact cosetBound_of_moves pi hpi 2 2 2 2 8 localBound_two centralizerBound_two
          (by decide) (by decide) hsize (by rw [hb]; decide)
          (fun l h1 h2 => by rw [hb] at h2 ⊢; interval_cases l <;> decide) π.ker hker g i hi
      · refine cosetBound_of_forall_cent_le fun y hy => ?_
        have hyg : MulAction.toPermHom A X y = (π g).1 := by
          have h1 : π (g⁻¹ * y) = 1 := mem_coset.mp hy
          have h2 : MulAction.toPermHom A X (g⁻¹ * y) = 1 := congrArg Subtype.val h1
          rw [map_mul, map_inv, inv_mul_eq_one] at h2
          exact h2.symm
        have h := cent_le pi hpi hsize π.ker hker y
          (by rw [hyg]; exact fun h => h0 (by rw [h, Equiv.Perm.support_one, Finset.card_empty]))
          (by rw [hyg]; exact fun h => h2 (Equiv.Perm.card_support_eq_two.mpr h))
        rwa [hb] at h
    have main := CommutingCosetCount.class_card_mul_top_le (π := π)
      (MulAction.toPermHom A X).rangeRestrict_surjective (fun t => weight t.1) hF
    rw [h24] at main
    have h588 := weight_sum_le hb (Top A X)
    omega
  · push Not at hs
    have main := class_card_mul_top_le_no_swap pi hpi localBound_two hsize hs
    rw [hb] at main hm
    exact (two_level_le (K := 23) main hm (by decide) ht (by decide) (by decide) (by decide)
      (by decide)).trans (by decide)

end Binary

theorem smaller_cases {G Y : Type} [Group G] [Finite G] [Finite Y] [MulAction G Y] [FaithfulSMul G Y]
    (h1 : 1 ≤ Nat.card Y) (h4 : Nat.card Y ≤ 4) : Strong (Nat.card Y) (Nat.card (ConjClasses G)) := by
  have h3 := GaronziMarotiIntransitiveReduction.class_card_le_small_degree G Y h1
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => by omega⟩
  · have := h3 (by omega); omega
  · have := h3 (by omega); omega
  · have := h3 (by omega); omega
  · exact FourPointPermutationClassBound.faithful_action_class_card_le_five G Y h

theorem intransitive_case {G Y : Type} [Group G] [Finite G] [Finite Y] [MulAction G Y] [FaithfulSMul G Y]
    (hn : 5 ≤ Nat.card Y) (hnot : ¬MulAction.IsPretransitive G Y)
    (ih : ∀ m, 1 ≤ m → m < Nat.card Y → FaithfulStrong m) :
    8 * Nat.card (ConjClasses G) ^ 3 ≤ 5 ^ Nat.card Y := by
  open PermutationCharacterRankSplit in
  obtain ⟨S, hS, hC⟩ := exists_nonempty_proper_invariant hnot
  have : FaithfulSMul (Kernel S) ↥(Sᶜ) := kernel_complement_faithful S
  have : Nonempty S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  have : Nonempty ↥(Sᶜ) := ⟨⟨hC.choose, hC.choose_spec⟩⟩
  have hposS : 1 ≤ Nat.card S := Nat.card_pos
  have hposC : 1 ≤ Nat.card ↥(Sᶜ) := Nat.card_pos
  have hlt := degrees_lt S hS hC
  have hsplit := conjugacyClass_card_le_normal_mul_quotient (Kernel S)
  let e := QuotientGroup.quotientKerEquivOfSurjective (projection S) (projection_surjective S)
  have hquot : Nat.card (ConjClasses (G ⧸ Kernel S)) ≤ Nat.card (ConjClasses (Image S)) :=
    Nat.card_le_card_of_surjective (ConjClasses.map e.symm.toMonoidHom)
      (ConjClasses.map_surjective e.symm.surjective)
  have hclass := hsplit.trans (Nat.mul_le_mul_left _ hquot)
  have hcard := card_split S
  have h := product_step hposC hposS (by omega) (ih _ hposC hlt.2 (Kernel S) ↥(Sᶜ) rfl)
    (ih _ hposS hlt.1 (Image S) S rfl)
  rw [Nat.add_comm, hcard] at h
  exact (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hclass 3)).trans h

theorem fibre_card_eq {A Ω X : Type} [Group A] [MulAction A Ω] [MulAction A X]
    [MulAction.IsPretransitive A X] (pi : Ω → X) (hpi : ∀ (g : A) (ω : Ω), pi (g • ω) = g • pi ω)
    (x y : X) : Nat.card {ω : Ω // pi ω = x} = Nat.card {ω : Ω // pi ω = y} := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq A x y
  refine Nat.card_congr ((MulAction.toPerm g).subtypeEquiv fun ω => ?_)
  change pi ω = x ↔ pi (g • ω) = g • x
  rw [hpi, (MulAction.injective g).eq_iff]

/-- A transitive group that is not primitive. -/
theorem block_case (hQ : SmallBlockCase) {G Y : Type} [Group G] [Finite G] [Finite Y] [MulAction G Y]
    [FaithfulSMul G Y] [MulAction.IsPretransitive G Y] (hn : 5 ≤ Nat.card Y)
    (hnot : ¬MulAction.IsPreprimitive G Y) (ih : ∀ m, 1 ≤ m → m < Nat.card Y → FaithfulStrong m) :
    8 * Nat.card (ConjClasses G) ^ 3 ≤ 5 ^ Nat.card Y := by
  let _ : Fintype G := Fintype.ofFinite _
  have : Nontrivial Y := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  obtain ⟨H₀, hH₀, hH₀t⟩ := originalPointStabilizer_exists_proper_cover (A := G) y₀ hnot
  have : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  obtain ⟨H, hHc, hH₀H⟩ := (eq_top_or_exists_le_coatom H₀).resolve_left hH₀t.ne
  have hlt : MulAction.stabilizer G y₀ < H := hH₀.lt.trans_le hH₀H
  have hprod := originalTransitiveBlock_degree_product y₀ H hlt.le
  obtain ⟨ha2, hb2⟩ := originalTransitiveBlock_factors_ge_two y₀ H hlt hHc.lt_top
  let pi := originalTransitiveBlockMap (A := G) y₀ H
  have hpi : ∀ (g : G) (y : Y), pi (g • y) = g • pi y := originalTransitiveBlockMap_equivariant y₀ H hlt.le
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  have : Nontrivial (G ⧸ H) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have : MulAction.IsPreprimitive G (G ⧸ H) := by
    refine (MulAction.isCoatom_stabilizer_iff_preprimitive G ((1 : G) : G ⧸ H)).mp ?_
    rwa [MulAction.stabilizer_quotient]
  set a := Nat.card {ω : Y // pi ω = ((1 : G) : G ⧸ H)} with hadef
  have hsize : ∀ x, Nat.card {ω : Y // pi ω = x} = a := fun x => fibre_card_eq pi hpi x _
  rw [Nat.card_eq_fintype_card] at hprod hb2
  have hprod' : a * Fintype.card (G ⧸ H) = Nat.card Y := hprod
  set b := Fintype.card (G ⧸ H) with hbdef
  have hblt : b < Nat.card Y := by
    rw [← hprod']; nlinarith
  have halt : a < Nat.card Y := by
    rw [← hprod']; nlinarith
  have htop : Strong b (Nat.card (ConjClasses (Top G (G ⧸ H)))) :=
    ih b (by omega) hblt (Top G (G ⧸ H)) (G ⧸ H) (by rw [Nat.card_eq_fintype_card])
  rw [← hprod']
  by_cases h5 : 5 ≤ a
  · exact large_block_step pi hpi a h5 hsize hb2 (ih a (by omega) halt) htop
  by_cases hb5 : 5 ≤ b
  · by_cases h4 : a = 4
    · rw [h4] at hsize ⊢
      exact four_block_step pi hpi hsize hb5 htop
    · exact hQ G Y (G ⧸ H) pi a hpi hsize (by omega) hb5 htop
  by_cases h2 : a = 2
  · rw [h2] at hsize hprod' ⊢
    have hb : b = 3 ∨ b = 4 := by omega
    rcases hb with hb | hb
    · rw [hb]
      exact binary_three_step pi hpi hsize hb (htop.2.2.1 hb)
    · rw [hb]
      exact binary_four_step pi hpi hsize hb (htop.2.2.2.1 hb)
  · exact small_block_step pi hpi a (by omega) hsize hb2 (by omega) htop

/-- The induction. -/
theorem faithfulStrong (hP : PrimitiveCase) (hQ : SmallBlockCase) (n : ℕ) (hn : 1 ≤ n) :
    FaithfulStrong n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G Y _ _ _ _ _ hY
    subst hY
    by_cases h4 : Nat.card Y ≤ 4
    · exact smaller_cases hn h4
    have h5 : 5 ≤ Nat.card Y := by omega
    refine ⟨by omega, by omega, by omega, by omega, fun _ => ?_⟩
    have ih' : ∀ m, 1 ≤ m → m < Nat.card Y → FaithfulStrong m := fun m h1 h2 => ih m h2 h1
    by_cases ht : MulAction.IsPretransitive G Y
    · by_cases hp : MulAction.IsPreprimitive G Y
      · exact hP G Y h5
      · exact block_case hQ h5 hp ih'
    · exact intransitive_case h5 ht ih'

end SymmetricSubgroupAsymptotics.StrongClassBoundInduction
