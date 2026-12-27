module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.FusionClassKernels

@[expose] public section

/-!
# Class sums of finite physical menus

The class form of `fusionPhysicalUnion_direct_orderRecurrence` for a finite menu of actions whose
entries have the labelled envelope `epi(J) ≤ L Φ(J)` and the order moments of every power of `Φ`.
Each axis splits into a hot part, bounded by the order moments of `Φ^q`, and a cold part, a
multiple of the class moment at degree `b = n - 2h` (`axis_classSum_le`). An entry of prefix
degree zero has no hot part: its moments of every even power force `Φ ≤ 1`
(`le_one_of_even_moments`). An entry with `D = 0` accepts nothing.

The hot parts form the scalar `menuScalar` and the cold parts the row `menuRow`
(`menu_classRecurrence`). The row decays exponentially (`menuRow_decay`), and so does the scalar,
given the coarse estimate (`menuScalar_decay`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

open OrderMoments

namespace ClassMenu

/-! ### One axis -/

theorem classTerm_le_card_pow {X : Type*} [Finite X] (s : ℕ) (J : Subgroup (Equiv.Perm X)) :
    classTerm s J ≤ (Nat.card J : ℝ) ^ s := by
  unfold classTerm
  have hA : (0 : ℝ) < Nat.card (Equiv.Perm X) := by exact_mod_cast Nat.card_pos
  have hN : (Nat.card (Subgroup.normalizer (J : Set (Equiv.Perm X))) : ℝ) ≤
      Nat.card (Equiv.Perm X) := by exact_mod_cast Subgroup.card_le_card_group _
  rw [div_le_iff₀ hA]
  calc
    (Nat.card (Subgroup.normalizer (J : Set (Equiv.Perm X))) : ℝ) * (Nat.card J : ℝ) ^ s ≤
        Nat.card (Equiv.Perm X) * (Nat.card J : ℝ) ^ s :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    _ = _ := mul_comm _ _

/-- Bounded moments of every even power force a weight of positive mass to be at most `1`. -/
theorem le_one_of_even_moments {X : Type*} [Fintype X] (c Φ : X → ℝ) (hc : ∀ x, 0 ≤ c x)
    (M : ℝ) (hm : ∀ k : ℕ, ∑ x, c x * Φ x ^ (2 * k) ≤ M) (x : X) (hx : 0 < c x) :
    Φ x ≤ 1 := by
  by_contra hlt
  have h1 : 1 < Φ x ^ 2 := by
    have := not_le.mp hlt
    nlinarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (M / c x) h1
  have hsum : c x * Φ x ^ (2 * k) ≤ ∑ y, c y * Φ y ^ (2 * k) :=
    Finset.single_le_sum (f := fun y ↦ c y * Φ y ^ (2 * k))
      (fun y _ ↦ mul_nonneg (hc y) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _))
      (Finset.mem_univ x)
  rw [div_lt_iff₀ hx] at hk
  rw [pow_mul] at hsum
  have := hm k
  linarith [mul_comm ((Φ x ^ 2) ^ k) (c x)]

/-- The hot part of an entry. An entry of prefix degree zero has none. -/
def entryHot (s b h v : ℕ) (D e : ℝ) : ℝ :=
  if v = 0 then 0 else fusionHotKernel (factorialOrderMoment s) b h v D 1 e

theorem entryHot_nonneg (s b h v : ℕ) {D e : ℝ} (hD : 0 ≤ D) : 0 ≤ entryHot s b h v D e := by
  unfold entryHot
  split_ifs
  · exact le_rfl
  · unfold fusionHotKernel factorialOrderMoment
    have := exactBenchmark_pos (b + 2 * h)
    have hom : 0 ≤ orderMoment s (b + fusionMoment e v b * v) := by
      rw [orderMoment_eq_fintype_sum]
      positivity
    positivity

/-- The class sum of one axis from the labelled envelope and the order moments of every power. -/
theorem axis_classSum_le {h : ℕ} (U : Subgroup (Equiv.Perm (Fin (2 * h)))) (b : ℕ)
    (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop) (hP : FusionOrbitNatural U P) (s : ℕ)
    (N : {N : Subgroup U // N.Normal}) (v : ℕ) (D e : ℝ)
    (Φ : Subgroup (Equiv.Perm (Fin b)) → ℝ) (hD : 0 ≤ D) (he : 0 ≤ e)
    (henv : ∀ J, fusionSurvivingEpiCount U P N J ≤ fusionLocalFactor b h v D e * Φ J)
    (hmom : ∀ q : ℕ, (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * Φ J ^ q) ≤
      orderMoment s (b + q * v)) :
    (∑ᶠ J : Subgroup (Equiv.Perm (Fin b)), classTerm s J * fusionClassSurvivingCount U P hP N J) /
        classBenchmark s (b + 2 * h) ≤
      entryHot s b h v D e + classColdKernel s b h D (16 * e) * classMomentRatio s b := by
  haveI := finite_subgroup_perm (X := Fin b)
  set L := fusionLocalFactor b h v D e with hLdef
  set T := fusionLocalThreshold b v e with hTdef
  have hcB := classBenchmark_pos s (b + 2 * h)
  have hRHS : 0 ≤ entryHot s b h v D e +
      classColdKernel s b h D (16 * e) * classMomentRatio s b :=
    add_nonneg (entryHot_nonneg s b h v hD)
      (mul_nonneg (classColdKernel_nonneg s b h hD) (classMomentRatio_nonneg s b))
  have hcount : ∀ J, fusionClassSurvivingCount U P hP N J ≤ L * Φ J := fun J ↦
    (fusionClassSurvivingCount_le_epiCount U P hP N J).trans (henv J)
  have hcm : classMoment s b = ∑ J : Subgroup (Equiv.Perm (Fin b)), classTerm s J := by
    unfold classMoment
    rw [finsum_eq_sum_of_fintype]
  have hcold : ∀ x : ℝ, x * L * T / classBenchmark s (b + 2 * h) =
      classColdKernel s b h D (16 * e) * (x / classBenchmark s b) :=
    fun x ↦ classKernel_cold_identity s b h v D e x
  rw [finsum_eq_sum_of_fintype]
  rcases hD.eq_or_lt with hD0 | hDpos
  · have hL0 : L = 0 := by
      rw [hLdef]
      unfold fusionLocalFactor
      rw [← hD0, zero_mul]
    have hle : ∑ J, classTerm s J * fusionClassSurvivingCount U P hP N J ≤ 0 := by
      apply Finset.sum_nonpos
      intro J _
      have h1 := hcount J
      rw [hL0, zero_mul] at h1
      exact mul_nonpos_of_nonneg_of_nonpos (classTerm_nonneg s J) h1
    exact (div_nonpos_of_nonpos_of_nonneg hle hcB.le).trans hRHS
  · have hL : 0 < L := by
      rw [hLdef]
      unfold fusionLocalFactor
      positivity
    have hΦ : ∀ J, 0 ≤ Φ J := by
      intro J
      have h1 : (0 : ℝ) ≤ fusionSurvivingEpiCount U P N J := by
        unfold fusionSurvivingEpiCount
        positivity
      have h2 := h1.trans (henv J)
      by_contra hneg
      have h3 : L * Φ J < 0 := mul_neg_of_pos_of_neg hL (not_le.mp hneg)
      linarith
    have hT1 : 1 ≤ T := fusionLocalThreshold_one_le b v he
    by_cases hv : v = 0
    · have hle1 : ∀ J, Φ J ≤ 1 := by
        intro J
        apply le_one_of_even_moments (fun J : Subgroup (Equiv.Perm (Fin b)) ↦
          (Nat.card J : ℝ) ^ s) Φ (fun _ ↦ by positivity) (orderMoment s b)
        · intro k
          have h1 := hmom (2 * k)
          rwa [hv, mul_zero, add_zero] at h1
        · exact pow_pos (by exact_mod_cast Nat.card_pos) s
      have hsum : ∑ J, classTerm s J * fusionClassSurvivingCount U P hP N J ≤
          classMoment s b * L * T := by
        rw [hcm, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro J _
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (classTerm_nonneg s J)
        calc
          _ ≤ L * Φ J := hcount J
          _ ≤ L * 1 := mul_le_mul_of_nonneg_left (hle1 J) hL.le
          _ ≤ L * T := mul_le_mul_of_nonneg_left hT1 hL.le
      calc
        _ ≤ classMoment s b * L * T / classBenchmark s (b + 2 * h) :=
          div_le_div_of_nonneg_right hsum hcB.le
        _ = classColdKernel s b h D (16 * e) * classMomentRatio s b := hcold _
        _ = _ := by
          unfold entryHot
          rw [if_pos hv, zero_add]
    · have hmq : ∑ J, classTerm s J * Φ J ^ fusionMoment e v b ≤
          orderMoment s (b + fusionMoment e v b * v) := by
        refine le_trans ?_ (hmom (fusionMoment e v b))
        apply Finset.sum_le_sum
        intro J _
        exact mul_le_mul_of_nonneg_right (classTerm_le_card_pow s J) (pow_nonneg (hΦ J) _)
      have hhc := weighted_hot_cold_sum_le (fun J ↦ classTerm s J)
        (fun J ↦ fusionClassSurvivingCount U P hP N J) Φ (fun J ↦ classTerm_nonneg s J) hL.le
        (fusionLocalThreshold_pos b v e) hΦ hcount (fusionMoment_pos e v b) hmq
      rw [← hcm] at hhc
      calc
        _ ≤ (L / T ^ (fusionMoment e v b - 1) * orderMoment s (b + fusionMoment e v b * v) +
            classMoment s b * L * T) / classBenchmark s (b + 2 * h) :=
          div_le_div_of_nonneg_right hhc hcB.le
        _ = L / T ^ (fusionMoment e v b - 1) * orderMoment s (b + fusionMoment e v b * v) /
              classBenchmark s (b + 2 * h) +
            classColdKernel s b h D (16 * e) * classMomentRatio s b := by
          rw [add_div, hcold]
          rfl
        _ ≤ _ := by
          apply add_le_add _ le_rfl
          unfold entryHot
          rw [if_neg hv]
          exact classKernel_hot_le s b h v hD

/-! ### A finite physical menu -/

section PhysicalMenu

variable {ι : Type*} [Fintype ι] (h : ι → ℕ) (U : ∀ i, Subgroup (Equiv.Perm (Fin (2 * h i))))

/-- The hot parts of the menu at degree `n`. -/
def menuScalar (s : ℕ) (v : ∀ i, {N : Subgroup (U i) // N.Normal} → ℕ)
    (D e : ∀ i, {N : Subgroup (U i) // N.Normal} → ℝ) (n : ℕ) : ℝ :=
  ∑ j : FusionPhysicalMenuAxis h U, (Nat.card (U j.1) : ℝ) ^ s *
    entryHot s (n - 2 * h j.1) (h j.1) (v j.1 j.2) (D j.1 j.2) (e j.1 j.2)

/-- The cold parts of the menu, each at the degree `n - 2h` of its complement. -/
def menuRow (s : ℕ) (D e : ∀ i, {N : Subgroup (U i) // N.Normal} → ℝ) (n m : ℕ) : ℝ :=
  ∑ j : FusionPhysicalMenuAxis h U, if 2 * h j.1 ≤ n ∧ n - 2 * h j.1 = m then
    (Nat.card (U j.1) : ℝ) ^ s *
      classColdKernel s (n - 2 * h j.1) (h j.1) (D j.1 j.2) (16 * e j.1 j.2) else 0

theorem menuScalar_nonneg (s : ℕ) (v : ∀ i, {N : Subgroup (U i) // N.Normal} → ℕ)
    (D e : ∀ i, {N : Subgroup (U i) // N.Normal} → ℝ) (hD : ∀ i N, 0 ≤ D i N) (n : ℕ) :
    0 ≤ menuScalar h U s v D e n :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (entryHot_nonneg _ _ _ _ (hD j.1 j.2))

theorem menuRow_nonneg (s : ℕ) (D e : ∀ i, {N : Subgroup (U i) // N.Normal} → ℝ)
    (hD : ∀ i N, 0 ≤ D i N) (n m : ℕ) : 0 ≤ menuRow h U s D e n m := by
  unfold menuRow
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact mul_nonneg (by positivity) (classColdKernel_nonneg _ _ _ (hD j.1 j.2))
  · exact le_rfl

theorem menuRow_forward (s : ℕ) (D e : ∀ i, {N : Subgroup (U i) // N.Normal} → ℝ)
    (hh : ∀ i, 0 < h i) {n m : ℕ} (hnm : n ≤ m) : menuRow h U s D e n m = 0 := by
  unfold menuRow
  apply Finset.sum_eq_zero
  intro j _
  have hj := hh j.1
  have hne : ¬(2 * h j.1 ≤ n ∧ n - 2 * h j.1 = m) := by omega
  rw [if_neg hne]

theorem menuRow_weighted_sum (s : ℕ) (D e : ∀ i, {N : Subgroup (U i) // N.Normal} → ℝ)
    (hh : ∀ i, 0 < h i) (f : ℕ → ℝ) (n : ℕ) (hn : ∀ i, 2 * h i ≤ n) :
    ∑ m ∈ Finset.range n, menuRow h U s D e n m * f m =
      ∑ j : FusionPhysicalMenuAxis h U, (Nat.card (U j.1) : ℝ) ^ s *
        classColdKernel s (n - 2 * h j.1) (h j.1) (D j.1 j.2) (16 * e j.1 j.2) *
          f (n - 2 * h j.1) := by
  simp only [menuRow, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hj : n - 2 * h j.1 < n := by
    have := hh j.1
    have := hn j.1
    omega
  rw [Finset.sum_eq_single (n - 2 * h j.1)]
  · rw [if_pos ⟨hn j.1, rfl⟩]
  · intro m _ hm
    have hne : ¬(2 * h j.1 ≤ n ∧ n - 2 * h j.1 = m) := fun h' ↦ hm h'.2.symm
    simp only [if_neg hne, zero_mul]
  · simp [Finset.mem_range.mpr hj]

/-- The class form of `fusionPhysicalUnion_direct_orderRecurrence`, through hot and cold parts. -/
theorem menu_classRecurrence (s n : ℕ) (hn : ∀ i, 2 * h i ≤ n) (hh : ∀ i, 0 < h i)
    (F : Set (Subgroup (Equiv.Perm (Fin n))))
    (P : ∀ i, Subgroup (U i × Equiv.Perm (Fin (n - 2 * h i))) → Prop)
    (hP : ∀ i, FusionOrbitNatural (U i) (P i))
    (hcover : ∀ H ∈ F, ∃ i, H ∈ FusionCanonicalFamily (U i) (hn i) (P i))
    (v : ∀ i, {N : Subgroup (U i) // N.Normal} → ℕ)
    (D e : ∀ i, {N : Subgroup (U i) // N.Normal} → ℝ)
    (Φ : ∀ i, {N : Subgroup (U i) // N.Normal} →
      Subgroup (Equiv.Perm (Fin (n - 2 * h i))) → ℝ)
    (hD : ∀ i N, 0 ≤ D i N) (he : ∀ i N, 0 ≤ e i N)
    (henvelope : ∀ i N J, fusionSurvivingEpiCount (U i) (P i) N J ≤
      fusionLocalFactor (n - 2 * h i) (h i) (v i N) (D i N) (e i N) * Φ i N J)
    (hmoment : ∀ i N (q : ℕ), (∑ J : Subgroup (Equiv.Perm (Fin (n - 2 * h i))),
      (Nat.card J : ℝ) ^ s * Φ i N J ^ q) ≤ orderMoment s (n - 2 * h i + q * v i N)) :
    familyClassSum s F / classBenchmark s n ≤
      menuScalar h U s v D e n +
        ∑ m ∈ Finset.range n, menuRow h U s D e n m * classMomentRatio s m := by
  have hcB := classBenchmark_pos s n
  have hlocal (i : ι) :
      familyClassSum s (FusionCanonicalFamily (U i) (hn i) (P i)) / classBenchmark s n ≤
        ∑ N : {N : Subgroup (U i) // N.Normal}, (Nat.card (U i) : ℝ) ^ s *
          (entryHot s (n - 2 * h i) (h i) (v i N) (D i N) (e i N) +
            classColdKernel s (n - 2 * h i) (h i) (D i N) (16 * e i N) *
              classMomentRatio s (n - 2 * h i)) := by
    have hb : n - 2 * h i + 2 * h i = n := Nat.sub_add_cancel (hn i)
    rw [familyClassSum_canonical]
    have hsum := fusionOrbitFamily_classSum_le (U i) (P i) (hP i) s
    calc
      _ ≤ ((Nat.card (U i) : ℝ) ^ s * ∑ᶠ N : {N : Subgroup (U i) // N.Normal},
          ∑ᶠ J : Subgroup (Equiv.Perm (Fin (n - 2 * h i))),
            classTerm s J * fusionClassSurvivingCount (U i) (P i) (hP i) N J) /
          classBenchmark s n := div_le_div_of_nonneg_right hsum hcB.le
      _ = (Nat.card (U i) : ℝ) ^ s * ∑ N : {N : Subgroup (U i) // N.Normal},
          (∑ᶠ J : Subgroup (Equiv.Perm (Fin (n - 2 * h i))),
            classTerm s J * fusionClassSurvivingCount (U i) (P i) (hP i) N J) /
          classBenchmark s n := by
        rw [finsum_eq_sum_of_fintype (fun N : {N : Subgroup (U i) // N.Normal} ↦
          ∑ᶠ J : Subgroup (Equiv.Perm (Fin (n - 2 * h i))),
            classTerm s J * fusionClassSurvivingCount (U i) (P i) (hP i) N J),
          mul_div_assoc, Finset.sum_div]
      _ ≤ (Nat.card (U i) : ℝ) ^ s * ∑ N : {N : Subgroup (U i) // N.Normal},
          (entryHot s (n - 2 * h i) (h i) (v i N) (D i N) (e i N) +
            classColdKernel s (n - 2 * h i) (h i) (D i N) (16 * e i N) *
              classMomentRatio s (n - 2 * h i)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro N _
        have h1 := axis_classSum_le (U i) (n - 2 * h i) (P i) (hP i) s N (v i N) (D i N)
          (e i N) (Φ i N) (hD i N) (he i N) (henvelope i N) (hmoment i N)
        rwa [hb] at h1
      _ = _ := Finset.mul_sum _ _ _
  have hcover' := familyClassSum_union_le s F
    (fun i ↦ FusionCanonicalFamily (U i) (hn i) (P i)) hcover
  calc
    _ ≤ (∑ i, familyClassSum s (FusionCanonicalFamily (U i) (hn i) (P i))) /
        classBenchmark s n := div_le_div_of_nonneg_right hcover' hcB.le
    _ = ∑ i, familyClassSum s (FusionCanonicalFamily (U i) (hn i) (P i)) /
        classBenchmark s n := Finset.sum_div _ _ _
    _ ≤ ∑ i, ∑ N : {N : Subgroup (U i) // N.Normal}, (Nat.card (U i) : ℝ) ^ s *
          (entryHot s (n - 2 * h i) (h i) (v i N) (D i N) (e i N) +
            classColdKernel s (n - 2 * h i) (h i) (D i N) (16 * e i N) *
              classMomentRatio s (n - 2 * h i)) := Finset.sum_le_sum fun i _ ↦ hlocal i
    _ = _ := by
      rw [menuRow_weighted_sum h U s D e hh _ n hn]
      unfold menuScalar
      rw [← Finset.sum_add_distrib, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun N _ ↦ ?_
      ring

theorem menuRow_decay (s : ℕ) (D e : ∀ i, {N : Subgroup (U i) // N.Normal} → ℝ)
    (hh : ∀ i, 0 < h i) (hD : ∀ i N, 0 ≤ D i N) (he : ∀ i N, 0 < e i N) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ m ∈ Finset.range n, menuRow h U s D e n m ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) := by
  obtain ⟨C, κ, hC, hκ, hb⟩ := classColdKernel_shifted_finite_sum s
    (fun j : FusionPhysicalMenuAxis h U ↦ h j.1)
    (fun j ↦ (Nat.card (U j.1) : ℝ) ^ s * D j.1 j.2) (fun j ↦ 16 * e j.1 j.2)
    (fun j ↦ mul_nonneg (by positivity) (hD j.1 j.2))
    (fun j ↦ by have := he j.1 j.2; positivity)
  refine ⟨C, κ, hC, hκ, ?_⟩
  filter_upwards [hb, Filter.eventually_all.mpr (fun i ↦ eventually_ge_atTop (2 * h i))]
    with n hn hw
  have hid := menuRow_weighted_sum h U s D e hh (fun _ ↦ 1) n hw
  simp only [mul_one] at hid
  rw [hid]
  refine le_trans (le_of_eq ?_) hn
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [classColdKernel_mul_left]

theorem menuScalar_decay (s : ℕ) (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (v : ∀ i, {N : Subgroup (U i) // N.Normal} → ℕ)
    (D e : ∀ i, {N : Subgroup (U i) // N.Normal} → ℝ)
    (hD : ∀ i N, 0 ≤ D i N) (he : ∀ i N, 0 < e i N) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      menuScalar h U s v D e n ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) := by
  have hj : ∀ j : FusionPhysicalMenuAxis h U, ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ b : ℕ in atTop,
      (Nat.card (U j.1) : ℝ) ^ s * entryHot s b (h j.1) (v j.1 j.2) (D j.1 j.2) (e j.1 j.2) ≤
        C * (2 : ℝ) ^ (-κ * (b : ℝ) ^ 2) := by
    intro j
    by_cases hv : v j.1 j.2 = 0
    · refine ⟨1, 1, one_pos, one_pos, Filter.Eventually.of_forall fun b ↦ ?_⟩
      unfold entryHot
      rw [if_pos hv, mul_zero]
      positivity
    · obtain ⟨C, κ, hC, hκ, hb⟩ := classHotKernel_eventually s hcoarse (h j.1) (v j.1 j.2)
        (Nat.pos_of_ne_zero hv) (hD j.1 j.2) (he j.1 j.2)
      refine ⟨(Nat.card (U j.1) : ℝ) ^ s * C, κ,
        mul_pos (pow_pos (by exact_mod_cast Nat.card_pos) s) hC, hκ, ?_⟩
      filter_upwards [hb] with b hb'
      unfold entryHot
      rw [if_neg hv, mul_assoc]
      exact mul_le_mul_of_nonneg_left hb' (by positivity)
  obtain ⟨C, κ, hC, hκ, hb⟩ := fusion_finite_shifted_decay _
    (fun j : FusionPhysicalMenuAxis h U ↦ 2 * h j.1) 2 hj
  refine ⟨C, κ, hC, hκ, ?_⟩
  filter_upwards [hb, eventually_ge_atTop 1] with n hn hn1
  unfold menuScalar
  refine hn.trans ?_
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  nlinarith

end PhysicalMenu

end ClassMenu

end SymmetricSubgroupAsymptotics

end
