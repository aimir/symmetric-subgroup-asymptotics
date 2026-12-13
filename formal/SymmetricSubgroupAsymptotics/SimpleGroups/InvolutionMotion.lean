import SymmetricSubgroupAsymptotics.SimpleGroups.SimpleIndexFloor
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Let `z` be an involution that commutes with a finite group `E`, and suppose that every nontrivial `v ∈ E` is conjugate
to `v * z` by an element that commutes with `z`. In every action `z` moves either no point or at least `2 * |E|` points.

Proof. Put `s y = #{v | v y = y} - #{v | v y = z y}` for a point `y` moved by `z`. Summing over `y`, the nontrivial `v` cancel,
so the sum is the number of points moved by `z`. Also `s y ≥ 0`, and if `s y > 0`, then the points `v y` and `v z y` are
`2 * |E : E_y|` different points with the same value `|E_y|`. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.InvolutionMotion
open MulAction Finset

section Free
variable {G Y E : Type*} [Group G] [MulAction G Y] [Fintype Y] [DecidableEq Y] [Group E] [Fintype E] (ι : E →* G) (z : G)

/-- The value of a point. -/
def value (y : Y) : ℤ := (univ.filter fun v : E => ι v • y = y).card - (univ.filter fun v : E => ι v • y = z • y).card

theorem sum_value [DecidableEq E] (hfree : ∀ y : Y, z • y ≠ y)
    (hconj : ∀ v : E, v ≠ 1 → ∃ f : G, f * ι v * f⁻¹ = ι v * z) (hcomm : ∀ v, ι v * z = z * ι v) (hz : z * z = 1) :
    ∑ y : Y, value ι z y = Fintype.card Y := by
  have h1 : ∀ y : Y, value ι z y = ∑ v : E, ((if ι v • y = y then 1 else 0) - (if ι v • y = z • y then 1 else 0) : ℤ) := by
    intro y
    rw [value, sum_sub_distrib, sum_boole, sum_boole]
  simp_rw [h1]
  rw [sum_comm, sum_eq_single (1 : E)]
  · rw [sum_congr rfl (g := fun _ => (1 : ℤ))]
    · simp
    · intro y _
      rw [map_one, one_smul, if_pos rfl, if_neg (hfree y).symm, sub_zero]
  · intro v _ hv
    obtain ⟨f, hf⟩ := hconj v hv
    rw [sum_sub_distrib, sub_eq_zero]
    refine Fintype.sum_equiv (MulAction.toPerm f) _ _ fun y => ?_
    have h2 : ι v • (f • y) = z • f • y ↔ ι v • y = y := by
      have h3 : ι v * z * f = f * ι v := by rw [← hf]; group
      constructor
      · intro h
        have h4 : (ι v * z) • (f • y) = f • y := by
          rw [hcomm, mul_smul, h, ← mul_smul, hz, one_smul]
        rw [← mul_smul, h3, mul_smul] at h4
        exact smul_left_cancel f h4
      · intro h
        have h4 : (ι v * z) • (f • y) = f • y := by rw [← mul_smul, h3, mul_smul, h]
        have h5 : z • (ι v * z) • (f • y) = z • f • y := by rw [h4]
        rw [← mul_smul, hcomm, ← mul_assoc, hz, one_mul] at h5
        exact h5
    simp only [toPerm_apply, h2]
  · intro h
    exact absurd (mem_univ _) h

theorem value_nonneg (hcomm : ∀ v, ι v * z = z * ι v) (y : Y) : 0 ≤ value ι z y := by
  classical
  rw [value, sub_nonneg, Nat.cast_le]
  rcases (univ.filter fun v : E => ι v • y = z • y).eq_empty_or_nonempty with h | ⟨w, hw⟩
  · rw [h]; simp
  · rw [mem_filter] at hw
    refine card_le_card_of_injOn (fun v => w⁻¹ * v) (fun v hv => ?_) fun a _ b _ h => mul_left_cancel h
    rw [mem_coe, mem_filter] at hv ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [map_mul, mul_smul, hv.2, ← hw.2, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]

theorem value_eq (hcomm : ∀ v, ι v * z = z * ι v) {y : Y} (hy : 0 < value ι z y) :
    (∀ v, ι v • y ≠ z • y) ∧ value ι z y = (univ.filter fun v : E => ι v • y = y).card := by
  classical
  have h : ∀ v, ι v • y ≠ z • y := by
    intro w hw
    have h1 : (univ.filter fun v : E => ι v • y = y).card ≤ (univ.filter fun v : E => ι v • y = z • y).card := by
      refine card_le_card_of_injOn (fun v => w * v) (fun v hv => ?_) fun a _ b _ h => mul_left_cancel h
      rw [mem_coe, mem_filter] at hv ⊢
      exact ⟨mem_univ _, by rw [map_mul, mul_smul, hv.2, hw]⟩
    rw [value, sub_pos, Nat.cast_lt] at hy
    omega
  refine ⟨h, ?_⟩
  rw [value, filter_eq_empty_iff.mpr fun v _ => h v]
  simp

theorem value_smul (hcomm : ∀ v, ι v * z = z * ι v) (w : E) (y : Y) : value ι z (ι w • y) = value ι z y := by
  classical
  have h : ∀ a b : Y, (a = b → ι w • a = ι w • b) := fun a b h => by rw [h]
  rw [value, value]
  congr 2
  · refine card_nbij' (fun v => w⁻¹ * v * w) (fun v => w * v * w⁻¹) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hv ⊢
      rw [map_mul, map_mul, mul_smul, mul_smul, hv, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
    · intro v hv
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hv ⊢
      rw [← mul_smul, ← map_mul, inv_mul_cancel_right, map_mul, mul_smul, hv]
    · intro v _; group
    · intro v _; group
  · refine card_nbij' (fun v => w⁻¹ * v * w) (fun v => w * v * w⁻¹) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hv ⊢
      have h1 : ι w⁻¹ * z * ι w = z := by rw [hcomm, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
      rw [map_mul, map_mul, mul_smul, mul_smul, hv, ← mul_smul, ← mul_smul, h1]
    · intro v hv
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hv ⊢
      rw [← mul_smul, ← map_mul, inv_mul_cancel_right, map_mul, mul_smul, hv, ← mul_smul, ← mul_smul, hcomm]
    · intro v _; group
    · intro v _; group

theorem value_z (hcomm : ∀ v, ι v * z = z * ι v) (y : Y) : value ι z (z • y) = value ι z y := by
  rw [value, value]
  congr 3
  · ext v
    simp only [mem_filter, mem_univ, true_and]
    rw [← mul_smul, hcomm, mul_smul]
    exact ⟨fun h => smul_left_cancel z h, fun h => by rw [h]⟩
  · ext v
    simp only [mem_filter, mem_univ, true_and]
    rw [← mul_smul, hcomm, mul_smul]
    exact ⟨fun h => smul_left_cancel z h, fun h => by rw [h]⟩

/-- The case in which `z` moves every point. -/
theorem le_card [Nonempty Y] (hfree : ∀ y : Y, z • y ≠ y)
    (hconj : ∀ v : E, v ≠ 1 → ∃ f : G, f * ι v * f⁻¹ = ι v * z) (hcomm : ∀ v, ι v * z = z * ι v) (hz : z * z = 1) :
    2 * Fintype.card E ≤ Fintype.card Y := by
  classical
  have hsum := sum_value ι z hfree hconj hcomm hz
  obtain ⟨y, -, hy⟩ : ∃ y ∈ (univ : Finset Y), 0 < value ι z y := by
    refine exists_lt_of_sum_lt (f := fun _ => (0 : ℤ)) ?_ |>.imp fun _ h => h
    rw [sum_const_zero, hsum]
    exact_mod_cast Fintype.card_pos
  obtain ⟨hne, hval⟩ := value_eq ι z hcomm hy
  set s := (univ.filter fun v : E => ι v • y = y).card with hs
  -- the two orbits
  let O : Finset Y := univ.image fun v : E => ι v • y
  let O' : Finset Y := univ.image fun v : E => ι v • z • y
  have hdis : Disjoint O O' := by
    rw [disjoint_left]
    intro u hu hu'
    obtain ⟨v, -, rfl⟩ := mem_image.mp hu
    obtain ⟨w, -, hw⟩ := mem_image.mp hu'
    apply hne (w⁻¹ * v)
    rw [map_mul, mul_smul, ← hw, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  have hfib : ∀ a : Y, (∀ v, ι v • a = a ↔ ι v • y = y) → (univ.image fun v : E => ι v • a).card * s = Fintype.card E := by
    intro a ha
    rw [← card_univ (α := E), card_eq_sum_card_image (fun v : E => ι v • a) univ, sum_const_nat]
    intro b hb
    obtain ⟨w, -, rfl⟩ := mem_image.mp hb
    rw [hs]
    refine card_nbij' (fun v => w⁻¹ * v) (fun v => w * v) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hv ⊢
      rw [← ha, map_mul, mul_smul, hv, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
    · intro v hv
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hv ⊢
      rw [map_mul, mul_smul, (ha v).mpr hv]
    · intro v _; group
    · intro v _; group
  have hO := hfib y fun _ => Iff.rfl
  have hO' := hfib (z • y) fun v => by
    rw [← mul_smul, hcomm, mul_smul]
    exact ⟨fun h => smul_left_cancel z h, fun h => by rw [h]⟩
  have h1 : ∑ u ∈ O ∪ O', value ι z u ≤ Fintype.card Y := by
    rw [← hsum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => value_nonneg ι z hcomm u
  have h2 : ∑ u ∈ O ∪ O', value ι z u = (O.card * s + O'.card * s : ℕ) := by
    rw [sum_union hdis, sum_congr rfl (g := fun _ => (s : ℤ)), sum_congr rfl (s₁ := O') (g := fun _ => (s : ℤ))]
    · rw [sum_const, sum_const]; push_cast; simp
    · intro u hu
      obtain ⟨v, -, rfl⟩ := mem_image.mp hu
      rw [value_smul ι z hcomm, value_z ι z hcomm, hval]
    · intro u hu
      obtain ⟨v, -, rfl⟩ := mem_image.mp hu
      rw [value_smul ι z hcomm, hval]
  rw [h2, Nat.cast_le] at h1
  calc 2 * Fintype.card E = O.card * s + O'.card * s := by
        rw [show O.card * s = Fintype.card E from hO, show O'.card * s = Fintype.card E from hO']; ring
    _ ≤ _ := h1

end Free

/-- `z` moves no point or at least `2 * |E|` points. -/
theorem le_card_moved {G X E : Type*} [Group G] [MulAction G X] [Finite X] [Group E] [Finite E] (ι : E →* G) {z : G}
    (hconj : ∀ v : E, v ≠ 1 → ∃ f : G, f * z = z * f ∧ f * ι v * f⁻¹ = ι v * z) (hcomm : ∀ v, ι v * z = z * ι v)
    (hz : z * z = 1) {x : X} (hx : z • x ≠ x) : 2 * Nat.card E ≤ Nat.card {y : X // z • y ≠ y} := by
  classical
  let C : Subgroup G := Subgroup.centralizer {z}
  have hC : ∀ g : C, (g : G) * z = z * g := fun g => Subgroup.mem_centralizer_singleton_iff.mp g.2
  letI : MulAction C {y : X // z • y ≠ y} :=
    { smul := fun g y => ⟨(g : G) • (y : X), fun h => y.2 (by
        rw [← mul_smul, ← hC, mul_smul] at h
        exact smul_left_cancel _ h)⟩
      one_smul := fun y => Subtype.ext (one_smul G (y : X))
      mul_smul := fun g h y => Subtype.ext (mul_smul (g : G) (h : G) (y : X)) }
  have hsmul : ∀ (g : C) (y : {y : X // z • y ≠ y}), ((g • y : {y : X // z • y ≠ y}) : X) = (g : G) • (y : X) :=
    fun _ _ => rfl
  let z' : C := ⟨z, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  let ι' : E →* C := ι.codRestrict C fun v => Subgroup.mem_centralizer_singleton_iff.mpr (hcomm v)
  letI := Fintype.ofFinite {y : X // z • y ≠ y}
  letI := Fintype.ofFinite E
  haveI : Nonempty {y : X // z • y ≠ y} := ⟨⟨x, hx⟩⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine le_card ι' z' (fun y h => y.2 (congrArg Subtype.val h)) (fun v hv => ?_) (fun v => Subtype.ext (hcomm v))
    (Subtype.ext hz)
  obtain ⟨f, hf, hf'⟩ := hconj v hv
  exact ⟨⟨f, Subgroup.mem_centralizer_singleton_iff.mpr hf⟩, Subtype.ext hf'⟩

/-- The bound for the index of proper subgroups of a simple group. -/
theorem floor {S E : Type} [Group S] [Finite S] [IsSimpleGroup S] [Group E] [Finite E] (ι : E →* S) {z : S}
    (hconj : ∀ v : E, v ≠ 1 → ∃ f : S, f * z = z * f ∧ f * ι v * f⁻¹ = ι v * z) (hcomm : ∀ v, ι v * z = z * ι v)
    (hz : z * z = 1) (hz1 : z ≠ 1) : SimpleIndexFloor.Floor S (2 * Nat.card E) := by
  intro K hK
  have hinj := PrimitiveSocleRawStructure.simple_cosetAction_injective K hK
  obtain ⟨x, hx⟩ : ∃ x : S ⧸ K, z • x ≠ x := by
    by_contra h
    push Not at h
    exact hz1 (hinj (Equiv.ext fun x => (h x).trans (one_smul S x).symm))
  rw [K.index_eq_card]
  exact (le_card_moved ι hconj hcomm hz hx).trans (Nat.card_le_card_of_injective _ Subtype.val_injective)

end SymmetricSubgroupAsymptotics.InvolutionMotion
