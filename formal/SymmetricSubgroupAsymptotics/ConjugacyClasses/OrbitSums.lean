module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassMoments

@[expose] public section

/-!
# Orbit sums

For a finite group `A` acting on a finite set `Y` and a weight `w`, the orbit sum is
`(1/|A|) ∑_y |Stab(y)| w(y)`. When `w` is constant on orbits it is the sum of `w` over the orbits
(`orbitSum_eq`, the weighted form of Burnside's lemma). Class sums are orbit sums: over a family
of subgroups closed under relabelling, the class sum is the orbit sum of `|H|^s` for relabelling
(`familyClassSum_eq_orbitSum`).

Two comparisons bound orbit sums. A map that sends orbits into orbits and meets every orbit of
the target bounds the target's orbit sum by the source's (`orbitSum_le_of_orbit_surjective`).
So a family of subgroups reached by relabelling a family of models has class sum at most the
orbit sum of the models, for any group of coordinate changes acting on them
(`familyClassSum_le_orbitSum`). An equivariant map along an injective homomorphism `A → A'`,
with fibres of size at most `D`, bounds the source's orbit sum by `D |A'|/|A|` times the
target's (`orbitSum_le_of_equivariant`): stabilizers can only grow along it. Finally, the number
of orbits on `q`-tuples is at least the `q`-th power of the number of orbits
(`card_orbits_pow_le`).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SymmetricSubgroupAsymptotics

open MulAction OrderMoments

section OrbitSum

variable (A : Type*) {Y : Type*} [Group A] [MulAction A Y]

/-- The orbit sum `(1/|A|) ∑_y |Stab(y)| w(y)`. -/
def orbitSum (w : Y → ℝ) : ℝ :=
  (∑ᶠ y, (Nat.card (stabilizer A y) : ℝ) * w y) / Nat.card A

variable {A}

theorem orbitSum_nonneg {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) : 0 ≤ orbitSum A w :=
  div_nonneg (finsum_nonneg fun y ↦ mul_nonneg (Nat.cast_nonneg _) (hw y)) (Nat.cast_nonneg _)

theorem orbitSum_mono [Finite Y] {w w' : Y → ℝ} (h : ∀ y, w y ≤ w' y) :
    orbitSum A w ≤ orbitSum A w' :=
  div_le_div_of_nonneg_right
    (finsum_le_finsum_of_le fun y ↦ mul_le_mul_of_nonneg_left (h y) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

/-- The orbit-stabilizer theorem with `Nat.card`. -/
theorem card_stabilizer_mul_card_orbit (x : Y) :
    Nat.card (stabilizer A x) * Nat.card (orbit A x) = Nat.card A := by
  rw [Nat.card_coe_set_eq, ← index_stabilizer, Subgroup.card_mul_index]

theorem card_stabilizer_smul (a : A) (x : Y) :
    Nat.card (stabilizer A (a • x)) = Nat.card (stabilizer A x) :=
  (Nat.card_congr (stabilizerEquivStabilizer (g := a) (a := x) (b := a • x) rfl).toEquiv).symm

theorem eq_of_orbitRel {w : Y → ℝ} (hw : ∀ (a : A) y, w (a • y) = w y) {y y' : Y}
    (h : orbitRel A Y y y') : w y = w y' := by
  obtain ⟨a, rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
  exact hw a y'

/-- Weighted Burnside: for a weight constant on orbits, the orbit sum is the sum over the
orbits. -/
theorem orbitSum_eq [Finite A] [Finite Y] {w : Y → ℝ} (hw : ∀ (a : A) y, w (a • y) = w y) :
    orbitSum A w = ∑ᶠ q : orbitRel.Quotient A Y, w q.out := by
  classical
  letI := Fintype.ofFinite Y
  haveI : Finite (orbitRel.Quotient A Y) := Quotient.finite _
  letI : Fintype (orbitRel.Quotient A Y) := Fintype.ofFinite _
  have hA : (0 : ℝ) < Nat.card A := by exact_mod_cast Nat.card_pos
  unfold orbitSum
  rw [div_eq_iff hA.ne', finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul,
    ← Fintype.sum_fiberwise (fun y : Y ↦ (Quotient.mk'' y : orbitRel.Quotient A Y))]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hmem : ∀ y : Y, (Quotient.mk'' y : orbitRel.Quotient A Y) = q ↔ y ∈ orbit A q.out := by
    intro y
    constructor
    · intro hy
      apply orbitRel_apply.mp
      apply Quotient.exact'
      rw [hy, Quotient.out_eq']
    · intro hy
      rw [← Quotient.out_eq' q]
      exact Quotient.sound' (orbitRel_apply.mpr hy)
  have hterm : ∀ y : {y : Y // (Quotient.mk'' y : orbitRel.Quotient A Y) = q},
      (Nat.card (stabilizer A y.1) : ℝ) * w y.1 =
        (Nat.card (stabilizer A q.out) : ℝ) * w q.out := by
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := mem_orbit_iff.mp ((hmem y).mp hy)
    rw [hw, card_stabilizer_smul]
  rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card {y : Y // (Quotient.mk'' y : orbitRel.Quotient A Y) = q} =
      Nat.card (orbit A q.out) := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight hmem)
  rw [hcard, ← card_stabilizer_mul_card_orbit (A := A) q.out]
  push_cast
  ring

/-- With weight `1` the orbit sum is the number of orbits. -/
theorem orbitSum_one [Finite A] [Finite Y] :
    orbitSum A (fun _ : Y ↦ (1 : ℝ)) = Nat.card (orbitRel.Quotient A Y) := by
  haveI : Finite (orbitRel.Quotient A Y) := Quotient.finite _
  letI : Fintype (orbitRel.Quotient A Y) := Fintype.ofFinite _
  rw [orbitSum_eq (fun _ _ ↦ rfl), finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]

/-- A map that sends orbits into orbits and meets every orbit of the target. The target's
orbit sum is at most the source's. -/
theorem orbitSum_le_of_orbit_surjective {A₀ Y₀ : Type*} [Group A₀] [MulAction A₀ Y₀]
    [Finite A₀] [Finite Y₀] [Finite A] [Finite Y] (f : Y₀ → Y)
    (hf : ∀ (a₀ : A₀) y₀, f (a₀ • y₀) ∈ orbit A (f y₀))
    (hsurj : ∀ y, ∃ y₀, y ∈ orbit A (f y₀))
    {w : Y → ℝ} {w₀ : Y₀ → ℝ} (hw : ∀ (a : A) y, w (a • y) = w y)
    (hw₀ : ∀ (a₀ : A₀) y₀, w₀ (a₀ • y₀) = w₀ y₀) (hw₀nonneg : ∀ y₀, 0 ≤ w₀ y₀)
    (hle : ∀ y₀, w (f y₀) ≤ w₀ y₀) :
    orbitSum A w ≤ orbitSum A₀ w₀ := by
  haveI : Finite (orbitRel.Quotient A₀ Y₀) := Quotient.finite _
  rw [orbitSum_eq hw, orbitSum_eq hw₀]
  have hrel : ∀ y₀ y₀' : Y₀, orbitRel A₀ Y₀ y₀ y₀' → orbitRel A Y (f y₀) (f y₀') := by
    intro y₀ y₀' h
    obtain ⟨a₀, rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
    exact orbitRel_apply.mpr (hf a₀ y₀')
  let φ : orbitRel.Quotient A₀ Y₀ → orbitRel.Quotient A Y := fun q₀ ↦ Quotient.mk'' (f q₀.out)
  have hφ : Function.Surjective φ := by
    intro q
    obtain ⟨y₀, hy₀⟩ := hsurj q.out
    refine ⟨Quotient.mk'' y₀, ?_⟩
    change (Quotient.mk'' (f (Quotient.mk'' y₀ : orbitRel.Quotient A₀ Y₀).out) :
      orbitRel.Quotient A Y) = q
    rw [← Quotient.out_eq' q]
    apply Quotient.sound'
    have h1 : orbitRel A Y (f (Quotient.mk'' y₀ : orbitRel.Quotient A₀ Y₀).out) (f y₀) :=
      hrel _ _ (Quotient.mk_out' y₀)
    have h2 : orbitRel A Y q.out (f y₀) := orbitRel_apply.mpr hy₀
    exact (orbitRel A Y).trans h1 ((orbitRel A Y).symm h2)
  refine finsum_le_of_surjective hφ (fun q₀ ↦ hw₀nonneg q₀.out) fun q₀ ↦ ?_
  have h : orbitRel A Y (φ q₀).out (f q₀.out) := by
    apply Quotient.exact'
    rw [Quotient.out_eq']
  rw [eq_of_orbitRel hw h]
  exact hle q₀.out

/-- A weighted fibre bound: if every fibre of `f` has at most `D` points, a sum over the source
is at most `D` times a sum over the target that dominates it pointwise. -/
theorem finsum_le_mul_of_fibre {Y' : Type*} [Finite Y] [Finite Y'] (f : Y → Y') (D : ℕ)
    (hD : ∀ y', Nat.card {y // f y = y'} ≤ D) {g : Y → ℝ} {g' : Y' → ℝ}
    (hg' : ∀ y', 0 ≤ g' y') (hle : ∀ y, g y ≤ g' (f y)) :
    ∑ᶠ y, g y ≤ D * ∑ᶠ y', g' y' := by
  classical
  letI := Fintype.ofFinite Y
  letI := Fintype.ofFinite Y'
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum,
    ← Fintype.sum_fiberwise f g]
  refine Finset.sum_le_sum fun y' _ ↦ ?_
  calc
    ∑ y : {y // f y = y'}, g y ≤ ∑ _y : {y // f y = y'}, g' y' :=
      Finset.sum_le_sum fun y _ ↦ by
        have h := hle y.1
        rwa [y.2] at h
    _ = Nat.card {y // f y = y'} * g' y' := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ D * g' y' := mul_le_mul_of_nonneg_right (by exact_mod_cast hD y') (hg' y')

/-- Stabilizers grow along an equivariant map. -/
theorem card_stabilizer_le_of_equivariant {A' Y' : Type*} [Group A'] [MulAction A' Y']
    [Finite A'] (ι : A →* A') (hι : Function.Injective ι) (f : Y → Y')
    (hf : ∀ (a : A) y, f (a • y) = ι a • f y) (y : Y) :
    Nat.card (stabilizer A y) ≤ Nat.card (stabilizer A' (f y)) := by
  refine Nat.card_le_card_of_injective (fun a ↦ ⟨ι a.1, ?_⟩) fun a b h ↦ ?_
  · rw [mem_stabilizer_iff, ← hf, mem_stabilizer_iff.mp a.2]
  · exact Subtype.ext (hι (congrArg Subtype.val h))

/-- An equivariant map along an injective homomorphism, with fibres of size at most `D`. -/
theorem orbitSum_le_of_equivariant {A' Y' : Type*} [Group A'] [MulAction A' Y'] [Finite A]
    [Finite A'] [Finite Y] [Finite Y'] (ι : A →* A') (hι : Function.Injective ι) (f : Y → Y')
    (hf : ∀ (a : A) y, f (a • y) = ι a • f y) (D : ℕ)
    (hD : ∀ y', Nat.card {y // f y = y'} ≤ D) {w : Y → ℝ} {w' : Y' → ℝ}
    (hw' : ∀ y', 0 ≤ w' y') (hle : ∀ y, w y ≤ w' (f y)) :
    orbitSum A w ≤ D * Nat.card A' / Nat.card A * orbitSum A' w' := by
  have hA : (0 : ℝ) < Nat.card A := by exact_mod_cast Nat.card_pos
  have hA' : (0 : ℝ) < Nat.card A' := by exact_mod_cast Nat.card_pos
  have hsum := finsum_le_mul_of_fibre f D hD
    (g := fun y ↦ (Nat.card (stabilizer A y) : ℝ) * w y)
    (g' := fun y' ↦ (Nat.card (stabilizer A' y') : ℝ) * w' y')
    (fun y' ↦ mul_nonneg (Nat.cast_nonneg _) (hw' y')) fun y ↦ by
      have hs : (Nat.card (stabilizer A y) : ℝ) ≤ Nat.card (stabilizer A' (f y)) := by
        exact_mod_cast card_stabilizer_le_of_equivariant ι hι f hf y
      calc
        (Nat.card (stabilizer A y) : ℝ) * w y ≤ Nat.card (stabilizer A y) * w' (f y) :=
          mul_le_mul_of_nonneg_left (hle y) (Nat.cast_nonneg _)
        _ ≤ Nat.card (stabilizer A' (f y)) * w' (f y) :=
          mul_le_mul_of_nonneg_right hs (hw' (f y))
  unfold orbitSum
  rw [div_le_iff₀ hA]
  calc
    _ ≤ (D : ℝ) * ∑ᶠ y', (Nat.card (stabilizer A' y') : ℝ) * w' y' := hsum
    _ = _ := by field_simp

/-- The number of orbits on `q`-tuples is at least the `q`-th power of the number of orbits. -/
theorem card_orbits_pow_le [Finite A] [Finite Y] (q : ℕ) :
    Nat.card (orbitRel.Quotient A Y) ^ q ≤ Nat.card (orbitRel.Quotient A (Fin q → Y)) := by
  haveI : Finite (orbitRel.Quotient A (Fin q → Y)) := Quotient.finite _
  let φ : orbitRel.Quotient A (Fin q → Y) → (Fin q → orbitRel.Quotient A Y) :=
    fun z i ↦ Quotient.mk'' (z.out i)
  have hφ : Function.Surjective φ := by
    intro t
    refine ⟨Quotient.mk'' fun i ↦ (t i).out, funext fun i ↦ ?_⟩
    obtain ⟨a, ha⟩ := mem_orbit_iff.mp (orbitRel_apply.mp
      (Quotient.mk_out' (s₁ := orbitRel A (Fin q → Y)) fun i ↦ (t i).out))
    change (Quotient.mk'' ((Quotient.mk'' fun i ↦ (t i).out :
      orbitRel.Quotient A (Fin q → Y)).out i) : orbitRel.Quotient A Y) = t i
    rw [← ha, Pi.smul_apply]
    conv_rhs => rw [← Quotient.out_eq' (t i)]
    exact Quotient.sound' (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨a, rfl⟩))
  have h := Nat.card_le_card_of_surjective φ hφ
  rwa [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin q), Fintype.card_fin] at h

/-- The orbit sum is at most the plain sum. -/
theorem orbitSum_le_finsum [Finite A] [Finite Y] {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) :
    orbitSum A w ≤ ∑ᶠ y, w y := by
  letI := Fintype.ofFinite Y
  have hA : (0 : ℝ) < Nat.card A := by exact_mod_cast Nat.card_pos
  unfold orbitSum
  rw [div_le_iff₀ hA, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hs : (Nat.card (stabilizer A y) : ℝ) ≤ Nat.card A := by
    exact_mod_cast Subgroup.card_le_card_group _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hs (hw y)

end OrbitSum

/-! ### Fibrations -/

section Fibration

variable {A Y B : Type*} [Group A] [MulAction A Y] [MulAction A B] (p : Y → B)
  (hp : ∀ (a : A) y, p (a • y) = a • p y)

/-- The stabilizer of a point of the base acts on its fibre. -/
def fibreAction (b : B) : MulAction (stabilizer A b) {y // p y = b} where
  smul a y := ⟨a.1 • y.1, by rw [hp, y.2]; exact a.2⟩
  one_smul y := Subtype.ext (one_smul A y.1)
  mul_smul a a' y := Subtype.ext (mul_smul a.1 a'.1 y.1)

/-- In a fibre, the stabilizer for the base stabilizer is the stabilizer for `A`. -/
theorem card_stabilizer_fibre (b : B) (y : {y // p y = b}) :
    @Nat.card (@stabilizer (stabilizer A b) {y // p y = b} _ (fibreAction p hp b) y) =
      Nat.card (stabilizer A y.1) := by
  letI := fibreAction p hp b
  refine Nat.card_congr
    { toFun := fun a ↦ ⟨a.1.1, mem_stabilizer_iff.mpr
        (congrArg Subtype.val (mem_stabilizer_iff.mp a.2))⟩
      invFun := fun a ↦ ⟨⟨a.1, mem_stabilizer_iff.mpr (by
          have h : p (a.1 • y.1) = p y.1 := by rw [mem_stabilizer_iff.mp a.2]
          rwa [hp, y.2] at h)⟩,
        mem_stabilizer_iff.mpr (Subtype.ext (mem_stabilizer_iff.mp a.2))⟩
      left_inv := fun a ↦ rfl
      right_inv := fun a ↦ rfl }

/-- An orbit sum over a fibration is the sum over the base of `|Stab(b)|/|A|` times the orbit
sum of the stabilizer of `b` on the fibre over `b`. For subgroups `J` of `S_m` as the base,
`|Stab(J)|/|A| = |N(J)|/m!`. -/
theorem orbitSum_fibration [Finite A] [Finite Y] [Finite B] (w : Y → ℝ) :
    orbitSum A w = ∑ᶠ b : B, (Nat.card (stabilizer A b) : ℝ) / Nat.card A *
      @orbitSum (stabilizer A b) {y // p y = b} _ (fibreAction p hp b) (fun y ↦ w y.1) := by
  classical
  letI := Fintype.ofFinite Y
  letI := Fintype.ofFinite B
  have hA : (0 : ℝ) < Nat.card A := by exact_mod_cast Nat.card_pos
  unfold orbitSum
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Fintype.sum_fiberwise p,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  letI := fibreAction p hp b
  have hb : (0 : ℝ) < Nat.card (stabilizer A b) := by exact_mod_cast Nat.card_pos
  rw [finsum_eq_sum_of_fintype]
  have hsum : ∑ y : {y // p y = b},
      (@Nat.card (@stabilizer (stabilizer A b) {y // p y = b} _ (fibreAction p hp b) y) : ℝ) *
        w y.1 = ∑ y : {y // p y = b}, (Nat.card (stabilizer A y.1) : ℝ) * w y.1 :=
    Finset.sum_congr rfl fun y _ ↦ by rw [card_stabilizer_fibre p hp b y]
  rw [hsum]
  field_simp

end Fibration

/-! ### Class sums as orbit sums -/

section ClassSums

variable {X : Type*}

theorem card_stabilizer_relabelFamily (P : Subgroup (Equiv.Perm X) → Prop)
    (hP : ∀ (σ : Equiv.Perm X) H, P H → P (relabelSubgroup σ H)) (H : {H // P H}) :
    @Nat.card (@stabilizer (Equiv.Perm X) {H // P H} _ (relabelFamilyAction P hP) H) =
      Nat.card (Subgroup.normalizer (H.1 : Set (Equiv.Perm X))) := by
  letI := relabelFamilyAction P hP
  exact Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦
    (mem_stabilizer_iff.trans Subtype.ext_iff).trans (mem_normalizer_iff_relabel σ H.1).symm)

/-- Over a family closed under relabelling, the class sum is the orbit sum of `|H|^s` for
relabelling. -/
theorem familyClassSum_eq_orbitSum [Finite X] (s : ℕ) (P : Subgroup (Equiv.Perm X) → Prop)
    (hP : ∀ (σ : Equiv.Perm X) H, P H → P (relabelSubgroup σ H)) :
    familyClassSum s {H | P H} =
      @orbitSum (Equiv.Perm X) {H // P H} _ (relabelFamilyAction P hP)
        (fun H ↦ (Nat.card H.1 : ℝ) ^ s) := by
  classical
  haveI := finite_subgroup_perm (X := X)
  letI := relabelFamilyAction P hP
  letI : Fintype {H // P H} := Fintype.ofFinite _
  unfold familyClassSum classTerm orbitSum
  change ∑ᶠ H : {H // P H}, _ = _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_div]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [card_stabilizer_relabelFamily P hP H]

/-- Class pointing. Let a family of subgroups be closed under relabelling and reached by
relabelling a family of models, and let a group of coordinate changes act on the models so that
each change is a relabelling. Then the class sum of the family is at most the orbit sum of the
models, for any weight dominating `|H|^s`. -/
theorem familyClassSum_le_orbitSum [Finite X] (s : ℕ) (P : Subgroup (Equiv.Perm X) → Prop)
    (hP : ∀ (σ : Equiv.Perm X) H, P H → P (relabelSubgroup σ H))
    {A₀ Y₀ : Type*} [Group A₀] [MulAction A₀ Y₀] [Finite A₀] [Finite Y₀]
    (f : Y₀ → Subgroup (Equiv.Perm X)) (hfP : ∀ y₀, P (f y₀))
    (hcover : ∀ H, P H → ∃ y₀ σ, relabelSubgroup σ (f y₀) = H)
    (hf : ∀ (a₀ : A₀) y₀, ∃ σ, f (a₀ • y₀) = relabelSubgroup σ (f y₀))
    {w₀ : Y₀ → ℝ} (hw₀ : ∀ (a₀ : A₀) y₀, w₀ (a₀ • y₀) = w₀ y₀) (hw₀nonneg : ∀ y₀, 0 ≤ w₀ y₀)
    (hle : ∀ y₀, (Nat.card (f y₀) : ℝ) ^ s ≤ w₀ y₀) :
    familyClassSum s {H | P H} ≤ orbitSum A₀ w₀ := by
  haveI := finite_subgroup_perm (X := X)
  rw [familyClassSum_eq_orbitSum s P hP]
  letI := relabelFamilyAction P hP
  refine orbitSum_le_of_orbit_surjective (fun y₀ ↦ (⟨f y₀, hfP y₀⟩ : {H // P H})) ?_ ?_ ?_ hw₀
    hw₀nonneg hle
  · intro a₀ y₀
    obtain ⟨σ, hσ⟩ := hf a₀ y₀
    exact mem_orbit_iff.mpr ⟨σ, Subtype.ext hσ.symm⟩
  · rintro ⟨H, hH⟩
    obtain ⟨y₀, σ, hσ⟩ := hcover H hH
    exact ⟨y₀, mem_orbit_iff.mpr ⟨σ, Subtype.ext hσ⟩⟩
  · intro σ H
    change (Nat.card (relabelSubgroup σ H.1) : ℝ) ^ s = _
    rw [card_relabelSubgroup_eq]

end ClassSums

end SymmetricSubgroupAsymptotics

end
