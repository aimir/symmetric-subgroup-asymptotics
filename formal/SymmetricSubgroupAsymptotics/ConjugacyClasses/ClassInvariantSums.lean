module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassMoments
public import SymmetricSubgroupAsymptotics.GroupTheory.InvariantTransfer

@[expose] public section

/-!
# Sums of an isomorphism invariant over conjugacy classes of subgroups

Let `f` be an isomorphism invariant of groups. Its sum over the conjugacy classes of subgroups of
`S_n` is `∑_H |N(H)|/n! f(H)` over the subgroups `H` (`sum_normalizer_mul_eq`). Over the classes
of even critical subgroups, this sum splits over the critical profiles, and for one profile it is
the sum of `f` over the orbits of the profile symmetries on the full model subgroups
(`evenCriticalClasses_invariantSum`).

The orbit sums come from a weighted Burnside lemma: for a function `φ` constant on the orbits of a
finite group `A`, `|A| ∑_orbits φ = ∑_x |A_x| φ(x)` (`sum_orbits_mul_card_eq_sum_stabilizer_mul`).
If a set `T ⊆ A` fixes every point and `|φ| ≤ B`, then `∑_orbits φ` differs from
`|T|/|A| ∑_x φ(x)` by at most `B` times the excess of the orbit count over `|T|/|A| |X|`
(`abs_sum_orbits_sub_le`). An equivalence of the points that carries one action onto another
carries the orbit sums of an invariant function (`sum_orbits_eq_of_equiv`).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SymmetricSubgroupAsymptotics

open MulAction

/-! ### Weighted orbit sums -/

section WeightedBurnside

variable {A X : Type*} [Group A] [MulAction A X]

theorem mem_orbit_out_iff (q : orbitRel.Quotient A X) (x : X) :
    x ∈ orbit A q.out ↔ Quotient.mk (orbitRel A X) x = q := by
  constructor
  · intro h
    rw [← Quotient.out_eq q]
    exact Quotient.sound (orbitRel_apply.mpr h)
  · intro h
    have h' : Quotient.mk (orbitRel A X) x = Quotient.mk (orbitRel A X) q.out := by
      rw [h, Quotient.out_eq]
    exact orbitRel_apply.mp (Quotient.exact h')

variable [Finite A]

/-- Weighted Burnside: for a function constant on the orbits, its sum over the orbits times `|A|`
is its sum over the points weighted by the stabilizer orders. -/
theorem sum_orbits_mul_card_eq_sum_stabilizer_mul [Fintype X] (φ : X → ℝ)
    (hφ : ∀ (a : A) (x : X), φ (a • x) = φ x) :
    (∑ᶠ q : orbitRel.Quotient A X, φ q.out) * Nat.card A =
      ∑ x : X, (Nat.card (stabilizer A x) : ℝ) * φ x := by
  classical
  haveI : Finite (orbitRel.Quotient A X) := Quotient.finite _
  letI : Fintype (orbitRel.Quotient A X) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, Finset.sum_mul,
    ← Fintype.sum_fiberwise (fun x : X ↦ Quotient.mk (orbitRel A X) x)
      (fun x ↦ (Nat.card (stabilizer A x) : ℝ) * φ x)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  haveI : Nonempty (orbit A q.out) := ⟨⟨q.out, mem_orbit_self _⟩⟩
  have horb : (0 : ℝ) < Nat.card (orbit A q.out) := by exact_mod_cast Nat.card_pos
  have hconst : ∀ x : {x : X // Quotient.mk (orbitRel A X) x = q},
      (Nat.card (stabilizer A x.1) : ℝ) * φ x.1 =
        (Nat.card A : ℝ) / Nat.card (orbit A q.out) * φ q.out := by
    intro x
    have hx : x.1 ∈ orbit A q.out := (mem_orbit_out_iff q x.1).mpr x.2
    have hos := Nat.card_congr (orbitProdStabilizerEquivGroup A x.1)
    rw [Nat.card_prod, orbit_eq_iff.mpr hx] at hos
    obtain ⟨a, ha⟩ := mem_orbit_iff.mp hx
    have hφx : φ x.1 = φ q.out := by rw [← ha, hφ]
    have hst : (Nat.card (stabilizer A x.1) : ℝ) =
        (Nat.card A : ℝ) / Nat.card (orbit A q.out) := by
      rw [eq_div_iff horb.ne']
      have h : Nat.card (stabilizer A x.1) * Nat.card (orbit A q.out) = Nat.card A := by
        rw [mul_comm]
        exact hos
      exact_mod_cast h
    rw [hst, hφx]
  rw [Finset.sum_congr rfl fun x _ ↦ hconst x, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hfib : (Fintype.card {x : X // Quotient.mk (orbitRel A X) x = q} : ℝ) =
      Nat.card (orbit A q.out) := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ (mem_orbit_out_iff q x).symm)
  rw [hfib]
  field_simp

/-- If every element of `T` fixes every point and `|φ| ≤ B`, then `|A| ∑_orbits φ` differs from
`|T| ∑_x φ(x)` by at most `B (|A| · #orbits - |T| |X|)`. -/
theorem abs_sum_orbits_mul_sub_le [Fintype X] (φ : X → ℝ)
    (hφ : ∀ (a : A) (x : X), φ (a • x) = φ x) (B : ℝ) (hB : ∀ x, |φ x| ≤ B)
    (T : Finset A) (hT : ∀ x : X, ∀ a ∈ T, a • x = x) :
    |(∑ᶠ q : orbitRel.Quotient A X, φ q.out) * Nat.card A - (T.card : ℝ) * ∑ x : X, φ x| ≤
      B * ((Nat.card (orbitRel.Quotient A X) : ℝ) * Nat.card A - T.card * Fintype.card X) := by
  have hw := sum_orbits_mul_card_eq_sum_stabilizer_mul (A := A) φ hφ
  have hc := card_orbits_mul_card_eq_sum_stabilizer (A := A) (X := X)
  have hstab : ∀ x : X, (T.card : ℝ) ≤ Nat.card (stabilizer A x) := by
    intro x
    have h : T.card ≤ Nat.card (stabilizer A x) := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_le_card_of_injective (fun a ↦ ⟨a.1, hT x a.1 a.2⟩)
        fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
    exact_mod_cast h
  have hcR : (Nat.card (orbitRel.Quotient A X) : ℝ) * Nat.card A =
      ∑ x : X, (Nat.card (stabilizer A x) : ℝ) := by
    exact_mod_cast hc
  rw [hw, Finset.mul_sum, ← Finset.sum_sub_distrib, hcR]
  calc |∑ x, ((Nat.card (stabilizer A x) : ℝ) * φ x - T.card * φ x)|
      ≤ ∑ x, |(Nat.card (stabilizer A x) : ℝ) * φ x - T.card * φ x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, B * ((Nat.card (stabilizer A x) : ℝ) - T.card) := by
        apply Finset.sum_le_sum
        intro x _
        have h0 : 0 ≤ (Nat.card (stabilizer A x) : ℝ) - T.card := sub_nonneg.mpr (hstab x)
        rw [← sub_mul, abs_mul, abs_of_nonneg h0, mul_comm]
        exact mul_le_mul_of_nonneg_right (hB x) h0
    _ = B * (∑ x : X, (Nat.card (stabilizer A x) : ℝ) - T.card * Fintype.card X) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        ring

/-- The orbit sum against `|T|/|A|` times the point sum, divided by `|A|`. -/
theorem abs_sum_orbits_sub_le [Fintype X] (φ : X → ℝ)
    (hφ : ∀ (a : A) (x : X), φ (a • x) = φ x) (B : ℝ) (hB : ∀ x, |φ x| ≤ B)
    (T : Finset A) (hT : ∀ x : X, ∀ a ∈ T, a • x = x) :
    |(∑ᶠ q : orbitRel.Quotient A X, φ q.out) - (T.card : ℝ) / Nat.card A * ∑ x : X, φ x| ≤
      B * ((Nat.card (orbitRel.Quotient A X) : ℝ) - (T.card : ℝ) / Nat.card A * Fintype.card X) := by
  have hA : (0 : ℝ) < Nat.card A := by exact_mod_cast Nat.card_pos
  have h := abs_sum_orbits_mul_sub_le φ hφ B hB T hT
  have h1 : (∑ᶠ q : orbitRel.Quotient A X, φ q.out) - (T.card : ℝ) / Nat.card A * ∑ x : X, φ x =
      ((∑ᶠ q : orbitRel.Quotient A X, φ q.out) * Nat.card A - (T.card : ℝ) * ∑ x : X, φ x) /
        Nat.card A := by
    field_simp
  have h2 : B * ((Nat.card (orbitRel.Quotient A X) : ℝ) -
        (T.card : ℝ) / Nat.card A * Fintype.card X) =
      B * ((Nat.card (orbitRel.Quotient A X) : ℝ) * Nat.card A - T.card * Fintype.card X) /
        Nat.card A := by
    field_simp
  rw [h1, h2, abs_div, abs_of_pos hA]
  exact div_le_div_of_nonneg_right h hA.le

end WeightedBurnside

/-! ### Orbit sums under an equivalence -/

section OrbitEquiv

variable {A B X Y : Type*} [Group A] [Group B] [MulAction A X] [MulAction B Y]

/-- If an equivalence of the points carries the action of `A` onto the action of `B`, the orbit
sums of a `B`-invariant function correspond. -/
theorem sum_orbits_eq_of_equiv (e : X ≃ Y)
    (h₁ : ∀ a : A, ∃ b : B, ∀ x, e (a • x) = b • e x)
    (h₂ : ∀ b : B, ∃ a : A, ∀ x, e (a • x) = b • e x)
    (φ : Y → ℝ) (hφ : ∀ (b : B) (y : Y), φ (b • y) = φ y) :
    ∑ᶠ q : orbitRel.Quotient A X, φ (e q.out) = ∑ᶠ q : orbitRel.Quotient B Y, φ q.out := by
  let E : orbitRel.Quotient A X ≃ orbitRel.Quotient B Y :=
    Quotient.congr e fun x x' ↦ by
      show x ∈ orbit A x' ↔ e x ∈ orbit B (e x')
      rw [mem_orbit_iff, mem_orbit_iff]
      constructor
      · rintro ⟨a, rfl⟩
        obtain ⟨b, hb⟩ := h₁ a
        exact ⟨b, (hb x').symm⟩
      · rintro ⟨b, hb⟩
        obtain ⟨a, ha⟩ := h₂ b
        exact ⟨a, e.injective ((ha x').trans hb)⟩
  have hE : ∀ x : X, E (Quotient.mk _ x) = Quotient.mk _ (e x) := fun x ↦ rfl
  rw [← finsum_comp_equiv E]
  refine finsum_congr fun q ↦ ?_
  have hEq : E q = Quotient.mk _ (e q.out) := by
    have h := hE q.out
    rwa [Quotient.out_eq] at h
  obtain ⟨b, hb⟩ := mem_orbit_iff.mp ((mem_orbit_out_iff (E q) (e q.out)).mpr hEq.symm)
  rw [← hb, hφ]

end OrbitEquiv

/-! ### Class sums of an invariant -/

section ClassSums

variable {X : Type} {f : ∀ (G : Type) [Group G], ℝ}

/-- An isomorphism invariant takes the same value on a subgroup and on the representative of its
conjugacy class. -/
theorem IsGroupInvariant.out_subgroupConjClass (hf : IsGroupInvariant f)
    (H : Subgroup (Equiv.Perm X)) : f (subgroupConjClass H).out = f H := by
  have h : subgroupConjClass (subgroupConjClass H).out = subgroupConjClass H :=
    Quotient.out_eq _
  obtain ⟨σ, hσ⟩ := (subgroupConjClass_eq_iff _ _).mp h
  rw [← hσ]
  exact hf.relabel σ H

variable (P : Subgroup (Equiv.Perm X) → Prop)
  (hP : ∀ (σ : Equiv.Perm X) H, P H → P (relabelSubgroup σ H))

include hP in
/-- Over a family closed under relabelling, `∑ |N(H)| f(H)` is `|Perm X|` times the sum of `f`
over the classes met. -/
theorem sum_normalizer_mul_eq [Finite X] (hf : IsGroupInvariant f) :
    ∑ᶠ H : {H // P H}, (Nat.card (Subgroup.normalizer (H.1 : Set (Equiv.Perm X))) : ℝ) * f H.1 =
      Nat.card (Equiv.Perm X) * ∑ᶠ c : familyClasses P, f c.1.out := by
  classical
  haveI := finite_subgroup_perm (X := X)
  letI := relabelFamilyAction P hP
  letI : Fintype {H // P H} := Fintype.ofFinite _
  haveI : Finite (familyClasses P) := Subtype.finite
  letI : Fintype (familyClasses P) := Fintype.ofFinite _
  haveI : Finite (orbitRel.Quotient (Equiv.Perm X) {H // P H}) := Quotient.finite _
  letI : Fintype (orbitRel.Quotient (Equiv.Perm X) {H // P H}) := Fintype.ofFinite _
  have hφ : ∀ (σ : Equiv.Perm X) (H : {H // P H}), f (σ • H).1 = f H.1 :=
    fun σ H ↦ hf.relabel σ H.1
  have hw := sum_orbits_mul_card_eq_sum_stabilizer_mul (A := Equiv.Perm X)
    (fun H : {H // P H} ↦ f H.1) hφ
  have hstab : ∀ H : {H // P H}, Nat.card (stabilizer (Equiv.Perm X) H) =
      Nat.card (Subgroup.normalizer (H.1 : Set (Equiv.Perm X))) := fun H ↦
    Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦
      (mem_stabilizer_iff.trans Subtype.ext_iff).trans (mem_normalizer_iff_relabel σ H.1).symm)
  -- The orbits are the classes met.
  let E : orbitRel.Quotient (Equiv.Perm X) {H // P H} → familyClasses P := fun q ↦
    Quotient.liftOn q (fun H ↦ (⟨subgroupConjClass H.1, H.1, H.2, rfl⟩ : familyClasses P))
      (by
        intro H K hHK
        obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hHK)
        apply Subtype.ext
        change subgroupConjClass H.1 = subgroupConjClass K.1
        rw [← hσ]
        exact subgroupConjClass_relabel σ K.1)
  have hE : Function.Bijective E := by
    constructor
    · intro q q'
      induction q using Quotient.inductionOn with
      | h H =>
        induction q' using Quotient.inductionOn with
        | h K =>
          intro h
          have hc : subgroupConjClass H.1 = subgroupConjClass K.1 := congrArg Subtype.val h
          obtain ⟨σ, hσ⟩ := (subgroupConjClass_eq_iff _ _).mp hc
          apply Quotient.sound
          apply MulAction.orbitRel_apply.mpr
          exact MulAction.mem_orbit_iff.mpr ⟨σ, Subtype.ext hσ⟩
    · rintro ⟨c, H, hH, rfl⟩
      exact ⟨Quotient.mk _ ⟨H, hH⟩, rfl⟩
  have hEval : ∀ q, f (E q).1.out = f q.out.1 := by
    intro q
    have hq : E q = E (Quotient.mk _ q.out) := by rw [Quotient.out_eq]
    rw [hq]
    exact hf.out_subgroupConjClass q.out.1
  have hsum : ∑ᶠ q : orbitRel.Quotient (Equiv.Perm X) {H // P H}, f q.out.1 =
      ∑ᶠ c : familyClasses P, f c.1.out := by
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    exact Fintype.sum_bijective E hE _ _ fun q ↦ (hEval q).symm
  rw [finsum_eq_sum_of_fintype (fun H : {H // P H} ↦
      (Nat.card (Subgroup.normalizer (H.1 : Set (Equiv.Perm X))) : ℝ) * f H.1), ← hsum,
    mul_comm (Nat.card (Equiv.Perm X) : ℝ), hw]
  exact Finset.sum_congr rfl fun H _ ↦ by rw [hstab]

include hP in
/-- The class sum of `f` over a family closed under relabelling is the sum of `f` over the classes
it meets. -/
theorem sum_classTerm_mul_eq [Finite X] (hf : IsGroupInvariant f) :
    ∑ᶠ H : {H // P H}, classTerm 0 H.1 * f H.1 = ∑ᶠ c : familyClasses P, f c.1.out := by
  classical
  haveI := finite_subgroup_perm (X := X)
  letI : Fintype {H // P H} := Fintype.ofFinite _
  have h := sum_normalizer_mul_eq P hP hf
  have hA : (0 : ℝ) < Nat.card (Equiv.Perm X) := by exact_mod_cast Nat.card_pos
  have hterm : ∀ H : {H // P H}, classTerm 0 H.1 * f H.1 =
      (Nat.card (Subgroup.normalizer (H.1 : Set (Equiv.Perm X))) : ℝ) * f H.1 /
        Nat.card (Equiv.Perm X) := by
    intro H
    unfold classTerm
    simp only [pow_zero, mul_one]
    ring
  rw [finsum_eq_sum_of_fintype (fun H : {H // P H} ↦
    (Nat.card (Subgroup.normalizer (H.1 : Set (Equiv.Perm X))) : ℝ) * f H.1)] at h
  rw [finsum_eq_sum_of_fintype (fun H : {H // P H} ↦ classTerm 0 H.1 * f H.1),
    Finset.sum_congr rfl fun H _ ↦ hterm H, ← Finset.sum_div, h]
  field_simp

end ClassSums

/-! ### Assembled profile families -/

section Assembled

variable {f : ∀ (G : Type) [Group G], ℝ}

/-- The sum of a function over the classes of a union of distinct profiles is the sum over the
profiles of its sums over the classes of each profile. -/
theorem sum_assembledOrbitProfilesClasses {τ ι X : Type} {Ω : ι → Type}
    {m : τ → ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}
    {P : ∀ t, Subgroup (Equiv.Perm (OrbitProfilePoints Ω (m t))) → Prop}
    [Fintype τ] [Finite X] [∀ i, Nonempty (Ω i)]
    (hm : Function.Injective m)
    (hfull : ∀ t K, P t K → OrbitProfileFull U 1 K)
    (htrans : ∀ i (x y : Ω i), ∃ u : U i, (u : Equiv.Perm (Ω i)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U) (F : SubgroupConjClasses X → ℝ) :
    ∑ᶠ c : assembledOrbitProfilesClasses m P X, F c.1 =
      ∑ t, ∑ᶠ c : assembledOrbitProfileClasses (P t) X, F c.1 := by
  classical
  haveI : Finite (Subgroup (Equiv.Perm X)) := finite_subgroup_perm
  haveI : Finite (SubgroupConjClasses X) := Quotient.finite _
  letI : Fintype (assembledOrbitProfilesClasses m P X) := Fintype.ofFinite _
  letI : ∀ t, Fintype (assembledOrbitProfileClasses (P t) X) := fun _ ↦ Fintype.ofFinite _
  let g : (Σ t, assembledOrbitProfileClasses (P t) X) → assembledOrbitProfilesClasses m P X :=
    fun q ↦ ⟨q.2.val, by
      obtain ⟨H, hH⟩ := q.2.property
      exact ⟨⟨H.val, q.1, H.property⟩, hH⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨t, c, H, rfl⟩ ⟨s, c', H', rfl⟩ he
      have hc : subgroupConjClass H.val = subgroupConjClass H'.val := congrArg Subtype.val he
      obtain rfl := assembledOrbitProfileClasses_disjoint hm hfull htrans hsep H H' hc
      have hcc : (⟨subgroupConjClass H.val, H, rfl⟩ : assembledOrbitProfileClasses (P t) X) =
          ⟨subgroupConjClass H'.val, H', rfl⟩ := Subtype.ext hc
      rw [hcc]
    · rintro ⟨c, ⟨H, t, hH⟩, rfl⟩
      exact ⟨⟨t, ⟨subgroupConjClass H, ⟨⟨H, hH⟩, rfl⟩⟩⟩, rfl⟩
  rw [finsum_eq_sum_of_fintype]
  simp_rw [finsum_eq_sum_of_fintype]
  rw [← Fintype.sum_bijective g hg (fun q ↦ F q.2.1) (fun c ↦ F c.1) fun q ↦ rfl]
  exact Fintype.sum_sigma (fun q : (Σ t, assembledOrbitProfileClasses (P t) X) ↦ F q.2.1)

/-- The sum of an invariant over the classes of one assembled profile family is its sum over the
orbits of the profile symmetries on the local family. -/
theorem sum_assembledOrbitProfileClasses {ι X : Type} {Ω : ι → Type} {m : ι → ℕ}
    {U : ∀ i, Subgroup (Equiv.Perm (Ω i))} {P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop}
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] [Finite X] [Finite ι]
    (hfull : ∀ K, P K → OrbitProfileFull U 1 K)
    (hnatural : OrbitProfileFamilyNatural Ω m U P)
    (htrans : ∀ i (x y : Ω i), ∃ u : U i, (u : Equiv.Perm (Ω i)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (e : OrbitProfilePoints Ω m ≃ X) (hf : IsGroupInvariant f) :
    ∑ᶠ c : assembledOrbitProfileClasses P X, f c.1.out =
      ∑ᶠ q : @MulAction.orbitRel.Quotient (orbitProfileSymmetries Ω m U) {K // P K} _
        (orbitProfileSymmetriesAction hnatural), f q.out.1 := by
  classical
  letI := orbitProfileSymmetriesAction hnatural
  haveI : Finite (Subgroup (Equiv.Perm X)) := finite_subgroup_perm
  haveI : Finite (SubgroupConjClasses X) := Quotient.finite _
  letI : Fintype (assembledOrbitProfileClasses P X) := Fintype.ofFinite _
  haveI : Finite (Subgroup (Equiv.Perm (OrbitProfilePoints Ω m))) := finite_subgroup_perm
  haveI : Finite {K // P K} := Subtype.finite
  haveI : Finite (orbitRel.Quotient (orbitProfileSymmetries Ω m U) {K // P K}) :=
    Quotient.finite _
  letI : Fintype (orbitRel.Quotient (orbitProfileSymmetries Ω m U) {K // P K}) :=
    Fintype.ofFinite _
  have hrel (K K' : {K // P K}) :
      (MulAction.orbitRel (orbitProfileSymmetries Ω m U) {K // P K}) K K' ↔
        orbitProfileClassMap e K = orbitProfileClassMap e K' := by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
      orbitProfileClassMap_eq_iff hfull htrans hsep e]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, congrArg Subtype.val hw⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, Subtype.ext hw⟩
  let g : MulAction.orbitRel.Quotient (orbitProfileSymmetries Ω m U) {K // P K} →
      assembledOrbitProfileClasses P X := fun q ↦
    Quotient.liftOn q
      (fun K ↦ ⟨orbitProfileClassMap e K,
        ⟨⟨relabelSubgroup e K.val, e, K.val, K.property, rfl⟩, rfl⟩⟩)
      (fun K K' h ↦ Subtype.ext ((hrel K K').mp h))
  have hg : Function.Bijective g := by
    constructor
    · intro q q'
      induction q using Quotient.inductionOn with
      | h K =>
        induction q' using Quotient.inductionOn with
        | h K' =>
          intro h
          exact Quotient.sound ((hrel K K').mpr (congrArg Subtype.val h))
    · rintro ⟨c, ⟨H, e', K, hK, hH⟩, rfl⟩
      refine ⟨Quotient.mk _ ⟨K, hK⟩, ?_⟩
      apply Subtype.ext
      change orbitProfileClassMap e ⟨K, hK⟩ = subgroupConjClass H
      unfold orbitProfileClassMap
      rw [← hH, ← subgroupConjClass_relabel (e.symm.trans e') (relabelSubgroup e K),
        relabelSubgroup_trans]
      have he : e.trans (e.symm.trans e') = e' := by
        ext x
        simp
      rw [he]
  have hgval : ∀ q, f (g q).1.out = f q.out.1 := by
    intro q
    have hq : g q = g (Quotient.mk _ q.out) := by rw [Quotient.out_eq]
    rw [hq]
    change f (subgroupConjClass (relabelSubgroup e q.out.1)).out = f q.out.1
    rw [hf.out_subgroupConjClass, hf.relabel]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact (Fintype.sum_bijective g hg _ _ fun q ↦ (hgval q).symm).symm

end Assembled

end SymmetricSubgroupAsymptotics
