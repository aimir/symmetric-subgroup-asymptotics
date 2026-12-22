module

public import SymmetricSubgroupAsymptotics.Counting.CriticalCommutatorForms
public import SymmetricSubgroupAsymptotics.GroupTheory.CriticalSubgroupSectors

@[expose] public section

/-!
# The subspaces whose canonical model subgroup lacks the typical structure

Let `p` be a critical profile of rank `r` with a block of `2^{1+4}_+`. By
`criticalLift_isCentralFrattiniTwoGroup`, the canonical model subgroup over a subspace `U` of
`F_2^r` has the typical structure unless one of three things happens.

* It is not full. These subspaces are counted by the canonical model subgroups.
* A nonzero combination `∑ c_x ω_x` of the forms of the nonabelian occurrences vanishes on `U`.
  If `S` is the support of `c`, the form is nondegenerate on the quotients of the occurrences in
  `S`, of dimension `2a ≥ 2|S|`, so these subspaces number at most
  `O(r y^{|S|} g_r)` for `y = 2^{11/5 - r/10}` (`card_isotropic_combination_le`). Summed over `c`
  this is `O(r ((1 + y)^r - 1) g_r)` (`card_commutator_bad_le`).
* `U` contains a nonzero vector whose coordinates at the nonabelian occurrences vanish. There are
  at most `2^{c_2 + 2 v_4}` such vectors, each in `g_{r-1}` subspaces (`card_center_bad_le`).

Here `g_r` is the number of subspaces of `F_2^r`. The three counts are combined in
`card_lift_not_structured_le`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open Module

namespace SymmetricSubgroupAsymptotics

/-- The number of subspaces of `F_2^r` that contain a given nonzero vector is `g_{r-1}`. -/
theorem card_submodule_mem {R : ℕ} {u : Fin R → ZMod 2} (hu : u ≠ 0) :
    Nat.card {U : Submodule (ZMod 2) (Fin R → ZMod 2) // u ∈ U} = binarySubspaceCount (R - 1) := by
  set W := Submodule.span (ZMod 2) {u}
  have hW : finrank (ZMod 2) W = 1 := finrank_span_singleton hu
  have hQ : finrank (ZMod 2) ((Fin R → ZMod 2) ⧸ W) = R - 1 := by
    have := Submodule.finrank_quotient_add_finrank W
    rw [hW, Module.finrank_fin_fun] at this
    omega
  calc Nat.card {U : Submodule (ZMod 2) (Fin R → ZMod 2) // u ∈ U} = Nat.card (Set.Ici W) :=
        Nat.card_congr (Equiv.subtypeEquivRight (fun U ↦ by
          rw [Set.mem_Ici, Submodule.span_singleton_le_iff_mem]))
    _ = Nat.card (Submodule (ZMod 2) ((Fin R → ZMod 2) ⧸ W)) :=
        Nat.card_congr (Submodule.comapMkQRelIso W).toEquiv.symm
    _ = binarySubspaceCount (R - 1) :=
        Nat.card_congr (Submodule.orderIsoMapComap (LinearEquiv.ofFinrankEq _
          (Fin (R - 1) → ZMod 2) (by rw [hQ, Module.finrank_fin_fun]))).toEquiv

/-- `∑_c y^{|supp c|} = (1 + y)^{|ι|}` over the functions `c : ι → F_2`. -/
theorem sum_pow_support_card {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ℝ) :
    ∑ c : ι → ZMod 2, y ^ (Finset.univ.filter (fun x ↦ c x ≠ 0)).card =
      (1 + y) ^ Fintype.card ι := by
  have h : ∀ c : ι → ZMod 2, y ^ (Finset.univ.filter (fun x ↦ c x ≠ 0)).card =
      ∏ x, (if c x = 0 then 1 else y) := by
    intro c
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  simp_rw [h]
  calc ∑ c : ι → ZMod 2, ∏ x, (if c x = 0 then (1 : ℝ) else y)
      = ∏ _x : ι, ∑ k : ZMod 2, (if k = 0 then (1 : ℝ) else y) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = (1 + y) ^ Fintype.card ι := by
        rw [Finset.prod_const, Finset.card_univ]
        congr 1
        rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide,
          Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
        simp

/-- `(1 + y)^m - 1 ≤ 2 m y` when `0 ≤ y` and `m y ≤ 1`. -/
theorem one_add_pow_sub_one_le {y : ℝ} {m : ℕ} (hy : 0 ≤ y) (hmy : (m : ℝ) * y ≤ 1) :
    (1 + y) ^ m - 1 ≤ 2 * ((m : ℝ) * y) := by
  have h1 : (1 + y) ^ m ≤ Real.exp ((m : ℝ) * y) := by
    calc (1 + y) ^ m ≤ (Real.exp y) ^ m :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp y]) m
      _ = Real.exp ((m : ℝ) * y) := by rw [← Real.exp_nat_mul]
  have hmy0 : 0 ≤ (m : ℝ) * y := by positivity
  have h2 := Real.abs_exp_sub_one_le (x := (m : ℝ) * y) (by rw [abs_of_nonneg hmy0]; exact hmy)
  rw [abs_of_nonneg hmy0] at h2
  have h3 := (abs_le.mp h2).2
  linarith

theorem natCard_subtype_mono {α : Type*} [Finite α] {P Q : α → Prop} (h : ∀ a, P a → Q a) :
    Nat.card {a // P a} ≤ Nat.card {a // Q a} := by
  refine Nat.card_le_card_of_injective (fun a ↦ ⟨a.1, h a.1 a.2⟩) ?_
  intro a b hab
  apply Subtype.ext
  have := congrArg Subtype.val hab
  exact this

theorem natCard_subtype_or_le {α : Type*} [Finite α] (P Q : α → Prop) :
    Nat.card {a // P a ∨ Q a} ≤ Nat.card {a // P a} + Nat.card {a // Q a} := by
  classical
  rw [← Nat.card_sum]
  refine Nat.card_le_card_of_injective
    (fun a ↦ if h : P a.1 then Sum.inl ⟨a.1, h⟩ else Sum.inr ⟨a.1, a.2.resolve_left h⟩) ?_
  intro a b hab
  dsimp only at hab
  by_cases ha : P a.1 <;> by_cases hb : P b.1
  · rw [dif_pos ha, dif_pos hb] at hab
    exact Subtype.ext (Subtype.mk.inj (Sum.inl_injective hab))
  · rw [dif_pos ha, dif_neg hb] at hab
    exact absurd hab Sum.inl_ne_inr
  · rw [dif_neg ha, dif_pos hb] at hab
    exact absurd hab Sum.inr_ne_inl
  · rw [dif_neg ha, dif_neg hb] at hab
    exact Subtype.ext (Subtype.mk.inj (Sum.inr_injective hab))

/-- A union bound for `Nat.card`. -/
theorem natCard_exists_le {α ι : Type*} [Finite α] (s : Finset ι) (P : ι → α → Prop) :
    Nat.card {a // ∃ i ∈ s, P i a} ≤ ∑ i ∈ s, Nat.card {a // P i a} := by
  classical
  haveI := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc (Finset.univ.filter (fun a ↦ ∃ i ∈ s, P i a)).card
      ≤ (s.biUnion (fun i ↦ Finset.univ.filter (P i))).card := Finset.card_le_card (by
        intro a ha
        obtain ⟨i, hi, h⟩ := (Finset.mem_filter.mp ha).2
        exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
    _ ≤ _ := Finset.card_biUnion_le

section Profile

variable (p : CriticalProfile)

/-- A nonzero combination of the occurrences, supported on the nonabelian ones. -/
def IsNonabelianCombination (c : CriticalProfileOccurrence p → ZMod 2) : Prop :=
  (∀ x, criticalLocalNonabelian x.1 = false → c x = 0) ∧ c ≠ 0

/-- The form `∑ c_x ω_x` on `F_2^r`. -/
def combinationForm (c : CriticalProfileOccurrence p → ZMod 2) (u v : Fin p.rank → ZMod 2) :
    ZMod 2 :=
  ∑ x, c x * criticalOccurrenceForm p x (criticalOccurrenceChart p u x)
    (criticalOccurrenceChart p v x)

theorem combinationForm_eq_sum_support (c : CriticalProfileOccurrence p → ZMod 2)
    (u v : Fin p.rank → ZMod 2) :
    combinationForm p c u v = ∑ x : {x // c x ≠ 0}, criticalOccurrenceForm p x.1
      (criticalOccurrenceChart p u x.1) (criticalOccurrenceChart p v x.1) := by
  unfold combinationForm
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x ↦ c x ≠ 0)]
  have h0 : ∑ x : {x // ¬ c x ≠ 0}, c x.1 * criticalOccurrenceForm p x.1
      (criticalOccurrenceChart p u x.1) (criticalOccurrenceChart p v x.1) = 0 :=
    Finset.sum_eq_zero (fun x _ ↦ by rw [not_not.mp x.2, zero_mul])
  rw [h0, add_zero]
  apply Finset.sum_congr rfl
  intro x _
  have h1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  rw [h1 _ x.2, one_mul]

/-- The subspaces on which a nonzero combination of the nonabelian forms vanishes. -/
theorem card_isotropic_combination_le {c : CriticalProfileOccurrence p → ZMod 2}
    (hc : IsNonabelianCombination p c) (h22 : 22 ≤ p.rank) :
    (Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) //
        ∀ u ∈ U, ∀ v ∈ U, combinationForm p c u v = 0} : ℝ) ≤
      (p.rank + 1) * (eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (3 / 4 : ℝ)) *
        ((2 : ℝ) ^ (-(p.rank : ℝ) / 10 + 11 / 5)) ^ (Finset.univ.filter (fun x ↦ c x ≠ 0)).card *
          binarySubspaceCount p.rank := by
  set S := {x : CriticalProfileOccurrence p // c x ≠ 0}
  have hnab : ∀ x : S, criticalLocalNonabelian x.1.1 = true := by
    intro x
    by_contra h
    exact x.2 (hc.1 x.1 (by simpa using h))
  let E := ∀ x : S, Fin (criticalOccurrenceRank p x.1) → ZMod 2
  let β : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2 :=
    ∑ x : S, (criticalOccurrenceForm p x.1).compl₁₂
      (LinearMap.proj (R := ZMod 2) (φ := fun y : S ↦ Fin (criticalOccurrenceRank p y.1) → ZMod 2) x)
      (LinearMap.proj (R := ZMod 2) (φ := fun y : S ↦ Fin (criticalOccurrenceRank p y.1) → ZMod 2) x)
  have hβ : ∀ e f : E, β e f = ∑ x : S, criticalOccurrenceForm p x.1 (e x) (f x) := by
    intro e f
    simp only [β, LinearMap.sum_apply]
    rfl
  have halt : ∀ e : E, β e e = 0 := fun e ↦ by
    rw [hβ]
    exact Finset.sum_eq_zero (fun x _ ↦ criticalLocalForm_self x.1.1 (e x))
  have hnd : ∀ e : E, (∀ f, β e f = 0) → e = 0 := by
    intro e he
    funext x
    show e x = 0
    apply criticalLocalForm_nondegenerate (hnab x)
    change ∀ w : Fin (criticalOccurrenceRank p x.1) → ZMod 2,
      criticalOccurrenceForm p x.1 (e x) w = 0
    intro w
    have h := he (Pi.single x w)
    rw [hβ, Finset.sum_eq_single x] at h
    · simpa using h
    · intro y _ hy
      simp [Pi.single_eq_of_ne hy]
    · simp
  let q : (Fin p.rank → ZMod 2) →ₗ[ZMod 2] E :=
    (LinearMap.pi fun x : S ↦ LinearMap.proj (R := ZMod 2)
      (φ := fun y : CriticalProfileOccurrence p ↦ Fin (criticalOccurrenceRank p y) → ZMod 2) x.1).comp
      (criticalOccurrenceChart p).toLinearMap
  have hq_apply : ∀ u (x : S), q u x = criticalOccurrenceChart p u x.1 := fun _ _ ↦ rfl
  have hq : Function.Surjective q := by
    intro e
    refine ⟨(criticalOccurrenceChart p).symm (fun x ↦ if h : c x ≠ 0 then e ⟨x, h⟩ else 0), ?_⟩
    funext x
    rw [hq_apply, LinearEquiv.apply_symm_apply, dif_pos x.2]
  set a := ∑ x : S, criticalOccurrenceRank p x.1 / 2 with ha_def
  have hfin : finrank (ZMod 2) E = 2 * a := by
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun]
    rw [ha_def, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ ↦ (criticalLocalRank_nonabelian (hnab x)).1)
  have hcount := card_isotropicPreimage_le_rpow β halt hnd hfin q hq
  have heq : Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) //
      ∀ u ∈ U, ∀ v ∈ U, combinationForm p c u v = 0} =
      Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) //
        ∀ u ∈ U, ∀ w ∈ U, β (q u) (q w) = 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun U ↦ by
      simp only [hβ, hq_apply, combinationForm_eq_sum_support]
      exact Iff.rfl))
  rw [heq]
  refine hcount.trans ?_
  have hS : (Finset.univ.filter (fun x ↦ c x ≠ 0)).card ≤ a := by
    rw [← Fintype.card_subtype]
    calc Fintype.card S = ∑ _x : S, 1 := by simp
      _ ≤ a := Finset.sum_le_sum (fun x _ ↦ (criticalLocalRank_nonabelian (hnab x)).2)
  set y : ℝ := (2 : ℝ) ^ (-(p.rank : ℝ) / 10 + 11 / 5) with hy
  have hy0 : 0 ≤ y := by positivity
  have hR22 : (22 : ℝ) ≤ p.rank := by exact_mod_cast h22
  have hy1 : y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hkey : ((a : ℝ) + 1) * (2 : ℝ) ^ (-((a : ℝ) * p.rank / 10) + 6 * a / 5) ≤
      y ^ (Finset.univ.filter (fun x ↦ c x ≠ 0)).card := by
    have h1 : ((a : ℝ) + 1) ≤ (2 : ℝ) ^ (a : ℝ) := by
      rw [Real.rpow_natCast]
      have : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
      exact_mod_cast this
    calc ((a : ℝ) + 1) * (2 : ℝ) ^ (-((a : ℝ) * p.rank / 10) + 6 * a / 5)
        ≤ (2 : ℝ) ^ (a : ℝ) * (2 : ℝ) ^ (-((a : ℝ) * p.rank / 10) + 6 * a / 5) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = y ^ a := by
          rw [← Real.rpow_add two_pos, hy, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1
          ring
      _ ≤ _ := pow_le_pow_of_le_one hy0 hy1 hS
  have hM : (0 : ℝ) ≤ (p.rank + 1) * (eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (3 / 4 : ℝ)) := by
    have := euler_positive
    positivity
  have hG : (0 : ℝ) ≤ binarySubspaceCount p.rank := Nat.cast_nonneg _
  calc ((a : ℝ) + 1) * (p.rank + 1) * (eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (3 / 4 : ℝ)) *
        (2 : ℝ) ^ (-((a : ℝ) * p.rank / 10) + 6 * a / 5) * binarySubspaceCount p.rank
      = (p.rank + 1) * (eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (3 / 4 : ℝ)) *
          (((a : ℝ) + 1) * (2 : ℝ) ^ (-((a : ℝ) * p.rank / 10) + 6 * a / 5)) *
            binarySubspaceCount p.rank := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkey hM) hG


/-- The subspaces on which some nonzero combination of the nonabelian forms vanishes. -/
theorem card_commutator_bad_le (h22 : 22 ≤ p.rank) :
    (Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // ∃ c,
        IsNonabelianCombination p c ∧ ∀ u ∈ U, ∀ v ∈ U, combinationForm p c u v = 0} : ℝ) ≤
      (p.rank + 1) * (eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (3 / 4 : ℝ)) *
        ((1 + (2 : ℝ) ^ (-(p.rank : ℝ) / 10 + 11 / 5)) ^
          Fintype.card (CriticalProfileOccurrence p) - 1) * binarySubspaceCount p.rank := by
  classical
  have hy0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(p.rank : ℝ) / 10 + 11 / 5) := by positivity
  have hM : (0 : ℝ) ≤ (p.rank + 1) * (eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (3 / 4 : ℝ)) := by
    have := euler_positive
    positivity
  have hG : (0 : ℝ) ≤ binarySubspaceCount p.rank := Nat.cast_nonneg _
  have h1 : Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // ∃ c,
      IsNonabelianCombination p c ∧ ∀ u ∈ U, ∀ v ∈ U, combinationForm p c u v = 0} ≤
      ∑ c ∈ Finset.univ.filter (IsNonabelianCombination p),
        Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) //
          ∀ u ∈ U, ∀ v ∈ U, combinationForm p c u v = 0} := by
    refine (natCard_subtype_mono (Q := fun U ↦ ∃ c ∈ Finset.univ.filter
      (IsNonabelianCombination p), ∀ u ∈ U, ∀ v ∈ U, combinationForm p c u v = 0) ?_).trans
      (natCard_exists_le _ _)
    rintro U ⟨c, hc, hcU⟩
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, hcU⟩
  have hΛ : Finset.univ.filter (IsNonabelianCombination p) ⊆ Finset.univ.erase 0 := by
    intro c hc
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hc).2.2, Finset.mem_univ _⟩
  have hsum : ∑ c ∈ Finset.univ.filter (IsNonabelianCombination p),
      ((2 : ℝ) ^ (-(p.rank : ℝ) / 10 + 11 / 5)) ^ (Finset.univ.filter (fun x ↦ c x ≠ 0)).card ≤
      (1 + (2 : ℝ) ^ (-(p.rank : ℝ) / 10 + 11 / 5)) ^
        Fintype.card (CriticalProfileOccurrence p) - 1 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hΛ (fun _ _ _ ↦ by positivity)).trans
      (le_of_eq ?_)
    rw [← sum_pow_support_card (ι := CriticalProfileOccurrence p),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
    simp
  calc (Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // ∃ c,
        IsNonabelianCombination p c ∧ ∀ u ∈ U, ∀ v ∈ U, combinationForm p c u v = 0} : ℝ)
      ≤ ∑ c ∈ Finset.univ.filter (IsNonabelianCombination p),
          (Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) //
            ∀ u ∈ U, ∀ v ∈ U, combinationForm p c u v = 0} : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ c ∈ Finset.univ.filter (IsNonabelianCombination p),
          (p.rank + 1) * (eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (3 / 4 : ℝ)) *
            ((2 : ℝ) ^ (-(p.rank : ℝ) / 10 + 11 / 5)) ^
              (Finset.univ.filter (fun x ↦ c x ≠ 0)).card * binarySubspaceCount p.rank :=
        Finset.sum_le_sum (fun c hc ↦
          card_isotropic_combination_le p (Finset.mem_filter.mp hc).2 h22)
    _ = (p.rank + 1) * (eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (3 / 4 : ℝ)) *
          (∑ c ∈ Finset.univ.filter (IsNonabelianCombination p),
            ((2 : ℝ) ^ (-(p.rank : ℝ) / 10 + 11 / 5)) ^
              (Finset.univ.filter (fun x ↦ c x ≠ 0)).card) * binarySubspaceCount p.rank := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hM) hG

/-- At most `2^{c_2 + 2 v_4}` vectors of `F_2^r` have zero coordinates at every nonabelian
occurrence. -/
theorem card_abelianCoordinates_le :
    Nat.card {u : Fin p.rank → ZMod 2 // ∀ x, criticalLocalNonabelian x.1 = true →
      criticalOccurrenceChart p u x = 0} ≤ 2 ^ (p.c2 + 2 * p.v4) := by
  set T := {x : CriticalProfileOccurrence p // criticalLocalNonabelian x.1 = false}
  have hinj : Function.Injective (fun u : {u : Fin p.rank → ZMod 2 // ∀ x,
      criticalLocalNonabelian x.1 = true → criticalOccurrenceChart p u x = 0} ↦
      (fun x : T ↦ criticalOccurrenceChart p u.1 x.1)) := by
    intro u v huv
    apply Subtype.ext
    apply (criticalOccurrenceChart p).injective
    funext x
    by_cases hx : criticalLocalNonabelian x.1 = true
    · rw [u.2 x hx, v.2 x hx]
    · exact congrFun huv ⟨x, by simpa using hx⟩
  refine (Nat.card_le_card_of_injective _ hinj).trans (le_of_eq ?_)
  rw [Nat.card_pi]
  simp only [natCard_binary_eq_two_pow, Module.finrank_fin_fun]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  have hkinds : (Finset.univ : Finset CriticalActionKind) = {.c2, .v4, .d8, .e8} := by decide
  rw [← Finset.sum_subtype (Finset.univ.filter (fun x : CriticalProfileOccurrence p ↦
    criticalLocalNonabelian x.1 = false)) (by simp), Finset.sum_filter]
  simp only [criticalOccurrenceRank, Fintype.sum_sigma, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, hkinds]
  simp [CriticalProfile.multiplicity, criticalLocalRank, criticalLocalNonabelian]
  all_goals omega

/-- The subspaces that contain a nonzero vector with zero coordinates at every nonabelian
occurrence. -/
theorem card_center_bad_le :
    (Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // ∃ u ∈ U, u ≠ 0 ∧
        ∀ x, criticalLocalNonabelian x.1 = true → criticalOccurrenceChart p u x = 0} : ℝ) ≤
      2 ^ (p.c2 + 2 * p.v4) * binarySubspaceCount (p.rank - 1) := by
  classical
  haveI : Fintype (Submodule (ZMod 2) (Fin p.rank → ZMod 2)) := Fintype.ofFinite _
  set V := Finset.univ.filter (fun u : Fin p.rank → ZMod 2 ↦ u ≠ 0 ∧
    ∀ x, criticalLocalNonabelian x.1 = true → criticalOccurrenceChart p u x = 0)
  have hsub : Finset.univ.filter (fun U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) ↦
      ∃ u ∈ U, u ≠ 0 ∧ ∀ x, criticalLocalNonabelian x.1 = true →
        criticalOccurrenceChart p u x = 0) ⊆ V.biUnion (fun u ↦ Finset.univ.filter (u ∈ ·)) := by
    intro U hU
    obtain ⟨u, huU, hu0, hu⟩ := (Finset.mem_filter.mp hU).2
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0, hu⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huU⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hfib : ∀ u ∈ V, (Finset.univ.filter
      (fun U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) ↦ u ∈ U)).card =
        binarySubspaceCount (p.rank - 1) := by
    intro u hu
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_submodule_mem (Finset.mem_filter.mp hu).2.1
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at h1
  have hV : V.card ≤ 2 ^ (p.c2 + 2 * p.v4) := by
    refine le_trans ?_ (card_abelianCoordinates_le p)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Finset.card_le_card (fun u hu ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.2⟩)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h2 := h1.trans (Nat.mul_le_mul hV le_rfl)
  exact_mod_cast h2

/-- The canonical model subgroup over `U` has the typical structure, and `d_2` of it is the
dimension of `U`. -/
def CriticalLiftTypical (U : Submodule (ZMod 2) (Fin p.rank → ZMod 2)) : Prop :=
  IsCentralFrattiniTwoGroup (canonicalLift (criticalOccurrenceProductQuotient p) U) ∧
    binaryQuotientRank (canonicalLift (criticalOccurrenceProductQuotient p) U) =
      finrank (ZMod 2) U

/-- The subspaces whose canonical model subgroup lacks the typical structure. -/
theorem card_lift_not_structured_le (hp : p.e8 ≠ 0) (h22 : 22 ≤ p.rank) :
    (Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) //
        ¬ CriticalLiftTypical p U} : ℝ) ≤
      ((binarySubspaceCount p.rank : ℝ) - Nat.card (CriticalCanonicalModelSubgroups p)) +
        (p.rank + 1) * (eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (3 / 4 : ℝ)) *
          ((1 + (2 : ℝ) ^ (-(p.rank : ℝ) / 10 + 11 / 5)) ^
            Fintype.card (CriticalProfileOccurrence p) - 1) * binarySubspaceCount p.rank +
        2 ^ (p.c2 + 2 * p.v4) * binarySubspaceCount (p.rank - 1) := by
  set π := criticalOccurrenceProductQuotient p
  have hπ : Function.Surjective π :=
    productBinaryQuotient_surjective _ _ _ _ (criticalOccurrenceQuotient_surjective p)
  set F : Subgroup (∀ x : CriticalProfileOccurrence p, CriticalOccurrenceGroup p x) → Prop :=
    fun H ↦ ∀ x, H.map (Pi.evalMonoidHom (CriticalOccurrenceGroup p) x) = ⊤
  set A : Submodule (ZMod 2) (Fin p.rank → ZMod 2) → Prop := fun U ↦ ∃ c,
    IsNonabelianCombination p c ∧ ∀ u ∈ U, ∀ v ∈ U, combinationForm p c u v = 0
  set Z : Submodule (ZMod 2) (Fin p.rank → ZMod 2) → Prop := fun U ↦ ∃ u ∈ U, u ≠ 0 ∧
    ∀ x, criticalLocalNonabelian x.1 = true → criticalOccurrenceChart p u x = 0
  have himp : ∀ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2), ¬ CriticalLiftTypical p U →
      ¬ F (canonicalLift π U) ∨ (A U ∨ Z U) := by
    intro U hU
    by_contra h
    simp only [not_or, not_not] at h
    obtain ⟨hF, hA, hZ⟩ := h
    apply hU
    have hcU : ∀ c : CriticalProfileOccurrence p → ZMod 2,
        (∀ x, criticalLocalNonabelian x.1 = false → c x = 0) → c ≠ 0 →
        ∃ u ∈ U, ∃ v ∈ U, ∑ x, c x * criticalOccurrenceForm p x
          (criticalOccurrenceChart p u x) (criticalOccurrenceChart p v x) ≠ 0 := by
      intro c hc0 hc
      by_contra hne
      simp only [not_exists, not_and, not_not] at hne
      exact hA ⟨c, ⟨hc0, hc⟩, hne⟩
    have hV : ∀ u ∈ U, (∀ x, criticalLocalNonabelian x.1 = true →
        criticalOccurrenceChart p u x = 0) → u = 0 := by
      intro u hu hux
      by_contra hu0
      exact hZ ⟨u, hu, hu0, hux⟩
    obtain ⟨h1, h2, -⟩ := criticalLift_isCentralFrattiniTwoGroup p hp U hF hcU hV
    exact ⟨h1, h2⟩
  have hle : Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) //
      ¬ CriticalLiftTypical p U} ≤
      Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) //
        ¬ F (canonicalLift π U) ∨ (A U ∨ Z U)} :=
    natCard_subtype_mono himp
  have hsplit := (hle.trans (natCard_subtype_or_le _ _)).trans
    (Nat.add_le_add_left (natCard_subtype_or_le A Z) _)
  have hfull : Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) //
      F (canonicalLift π U)} = Nat.card (CriticalCanonicalModelSubgroups p) :=
    Nat.card_congr ((canonicalLiftFilterEquiv π hπ F).trans
      (criticalCanonicalModelEquivOccurrences p).symm)
  have hnot : (Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) //
      ¬ F (canonicalLift π U)} : ℝ) =
      (binarySubspaceCount p.rank : ℝ) - Nat.card (CriticalCanonicalModelSubgroups p) := by
    have h := natCard_eq_add_compl (fun U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) ↦
      F (canonicalLift π U))
    unfold binarySubspaceCount
    rw [h, hfull]
    push_cast
    ring
  have hsplit' : (Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) //
      ¬ CriticalLiftTypical p U} : ℝ) ≤
      (Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // ¬ F (canonicalLift π U)} : ℝ) +
        Nat.card {U // A U} + Nat.card {U // Z U} := by
    exact_mod_cast (show _ ≤ _ + (_ + _) from hsplit).trans (le_of_eq (by ring))
  rw [hnot] at hsplit'
  have hA := card_commutator_bad_le p h22
  have hZ := card_center_bad_le p
  linarith

end Profile

end SymmetricSubgroupAsymptotics
