module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.FusionClassKernels
public import SymmetricSubgroupAsymptotics.OrderMoments.FusionOrderWidth

@[expose] public section

/-!
# Class kernels of arbitrary width

The class forms of the width kernels of `FusionOrderWidth`. A local action of width `w` points
from degree `b` to degree `b + w`, and its class ratio carries `B̃_s(b) / B̃_s(b + w)`
(`classWidthPointingRatio`), which decays like `2^{-⌊w/2⌋ b/4}` up to polynomial factors
(`classWidthPointingRatio_le`). Cold kernels and forward rows of arbitrary width follow
(`classWidthColdKernel`, `classWidthColdRow`).

A fusion family whose surviving epimorphisms, summed over the axes, number at most `X` for every
source has class ratio at most the width pointing ratio times `|U|^s X` times the class moment ratio
at the source degree (`fusionOrbitFamily_classRatio_le_of_epiSum`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

open OrderMoments

/-! ### Parity coefficients across parities -/

theorem classParityCoefficient_upper (s ε k : ℕ) :
    classParityCoefficient s ε k ≤
      3 ^ s * ((k : ℚ) + 1) * classCriticalCoefficient s k := by
  unfold classParityCoefficient
  have h3 : (1 : ℚ) ≤ 3 ^ s := one_le_pow₀ (by norm_num)
  have hc := classCriticalCoefficient_nonneg s k
  have hk0 : (0 : ℚ) ≤ k := by positivity
  have h3k : 0 ≤ (3 : ℚ) ^ s * (k : ℚ) * classCriticalCoefficient s k := by positivity
  have h3c : classCriticalCoefficient s k ≤ 3 ^ s * classCriticalCoefficient s k :=
    le_mul_of_one_le_left hc h3
  split_ifs with hk
  · have hs := classCriticalCoefficient_shift_le s (k - 1) 1
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1, pow_one] at hs
    have h1 := mul_le_mul_of_nonneg_left hs (show (0 : ℚ) ≤ 3 ^ s by positivity)
    nlinarith
  · nlinarith

theorem classParityCoefficient_cross_shift (s ε δ k t : ℕ) :
    classParityCoefficient s ε k ≤
      3 ^ s * ((k : ℚ) + 1) * ((k + t : ℕ) : ℚ) ^ t * classParityCoefficient s δ (k + t) := by
  have hs := classCriticalCoefficient_shift_le s k t
  calc
    _ ≤ 3 ^ s * ((k : ℚ) + 1) * classCriticalCoefficient s k :=
      classParityCoefficient_upper s ε k
    _ ≤ 3 ^ s * ((k : ℚ) + 1) * (((k + t : ℕ) : ℚ) ^ t * classCriticalCoefficient s (k + t)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (critical_le_classParity s δ (k + t)) (by positivity)

/-! ### The class width pointing ratio -/

/-- The class width pointing ratio `B̃_s(b) / B̃_s(b + w)`. -/
def classWidthPointingRatio (s b w : ℕ) : ℝ :=
  classBenchmark s b / classBenchmark s (b + w)

theorem classWidthPointingRatio_nonneg (s b w : ℕ) : 0 ≤ classWidthPointingRatio s b w := by
  unfold classWidthPointingRatio
  have hb := classBenchmark_pos s b
  have hn := classBenchmark_pos s (b + w)
  positivity

theorem classWidthPointingRatio_eq (s b w : ℕ) :
    classWidthPointingRatio s b w =
      ((weightedGaussianSum s (halfDegree b) : ℝ) /
        weightedGaussianSum s (halfDegree (b + w))) *
      ((classParityCoefficient s (parity b) (halfDegree b) : ℝ) /
        classParityCoefficient s (parity (b + w)) (halfDegree (b + w))) := by
  unfold classWidthPointingRatio classBenchmark
  rw [mul_div_mul_comm]

/-- The class form of `weightedWidthPointingRatio_le`. -/
theorem classWidthPointingRatio_le (s b w : ℕ) :
    classWidthPointingRatio s b w ≤
      ((2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * 3 ^ s) *
        ((eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (((w : ℝ) + 1) / 4)) *
          ((b + w + 1 : ℕ) : ℝ) ^ (w + 2) * (2 : ℝ) ^ (-(halfDegree w : ℝ) * b / 4)) := by
  let k := halfDegree b
  let t := halfDegree (b + w) - k
  have hkt : k + t = halfDegree (b + w) := by dsimp [k, t, halfDegree]; omega
  have htw : t ≤ w := by dsimp [t, k, halfDegree]; omega
  have hht : halfDegree w ≤ t := by dsimp [t, k, halfDegree]; omega
  have hkb : b ≤ 2 * k + 1 := by dsimp [k, halfDegree]; omega
  have hkn : 2 * (k + t) ≤ b + w := by rw [hkt]; unfold halfDegree; omega
  have hφ := euler_positive
  have hcoefpos : 0 < (classParityCoefficient s (parity (b + w)) (k + t) : ℝ) := by
    exact_mod_cast classParityCoefficient_pos s (parity (b + w)) (k + t)
  have hcoef : (classParityCoefficient s (parity b) k : ℝ) /
      classParityCoefficient s (parity (b + w)) (k + t) ≤
      3 ^ s * ((k : ℝ) + 1) * ((k + t : ℕ) : ℝ) ^ t := by
    apply (div_le_iff₀ hcoefpos).mpr
    exact_mod_cast classParityCoefficient_cross_shift s (parity b) (parity (b + w)) k t
  have hgauss : (weightedGaussianSum s k : ℝ) / weightedGaussianSum s (k + t) ≤
      eulerProduct⁻¹ ^ 2 * ((k : ℝ) + 1) *
        (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4 + (-(t : ℝ) * k / 2 - (t : ℝ) ^ 2 / 4 + 1 / 4)) := by
    apply (weightedGaussianRatio_le s k t).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (Nat.cast_nonneg (α := ℝ) t)]
  have hpoly : ((k : ℝ) + 1) ^ 2 * ((k + t : ℕ) : ℝ) ^ t ≤
      ((b + w + 1 : ℕ) : ℝ) ^ (w + 2) := by
    have hk : (k : ℝ) + 1 ≤ ((b + w + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show k + 1 ≤ b + w + 1 by omega)
    have hn : ((k + t : ℕ) : ℝ) ≤ ((b + w + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show k + t ≤ b + w + 1 by omega)
    have h1 : (1 : ℝ) ≤ ((b + w + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ b + w + 1 by omega)
    calc
      _ ≤ ((b + w + 1 : ℕ) : ℝ) ^ 2 * ((b + w + 1 : ℕ) : ℝ) ^ t :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hk 2)
          (pow_le_pow_left₀ (by positivity) hn t) (by positivity) (by positivity)
      _ = ((b + w + 1 : ℕ) : ℝ) ^ (t + 2) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := pow_le_pow_right₀ h1 (by omega)
  have hexp : -(t : ℝ) * k / 2 - (t : ℝ) ^ 2 / 4 + 1 / 4 ≤
      ((w : ℝ) + 1) / 4 + (-(halfDegree w : ℝ) * b / 4) := by
    have hhtR : (halfDegree w : ℝ) ≤ (t : ℝ) := by exact_mod_cast hht
    have hhwR : (halfDegree w : ℝ) ≤ (w : ℝ) := by
      exact_mod_cast (show halfDegree w ≤ w by unfold halfDegree; omega)
    have hkbR : (b : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hkb
    nlinarith [sq_nonneg (t : ℝ),
      mul_nonneg (sub_nonneg.mpr hhtR) (show 0 ≤ (k : ℝ) by positivity),
      mul_nonneg (show 0 ≤ (halfDegree w : ℝ) by positivity) (sub_nonneg.mpr hkbR)]
  rw [classWidthPointingRatio_eq, ← hkt]
  change ((weightedGaussianSum s k : ℝ) / weightedGaussianSum s (k + t)) *
    ((classParityCoefficient s (parity b) k : ℝ) /
      classParityCoefficient s (parity (b + w)) (k + t)) ≤ _
  have hratio0 : (0 : ℝ) ≤ (classParityCoefficient s (parity b) k : ℝ) /
      classParityCoefficient s (parity (b + w)) (k + t) :=
    div_nonneg (by exact_mod_cast (classParityCoefficient_pos _ _ _).le) hcoefpos.le
  calc
    _ ≤ (eulerProduct⁻¹ ^ 2 * ((k : ℝ) + 1) *
          (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4 + (-(t : ℝ) * k / 2 - (t : ℝ) ^ 2 / 4 + 1 / 4))) *
        (3 ^ s * ((k : ℝ) + 1) * ((k + t : ℕ) : ℝ) ^ t) :=
      mul_le_mul hgauss hcoef hratio0 (by positivity)
    _ = 3 ^ s * eulerProduct⁻¹ ^ 2 * (((k : ℝ) + 1) ^ 2 * ((k + t : ℕ) : ℝ) ^ t) *
        (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4 + (-(t : ℝ) * k / 2 - (t : ℝ) ^ 2 / 4 + 1 / 4)) := by
      ring
    _ ≤ 3 ^ s * eulerProduct⁻¹ ^ 2 * ((b + w + 1 : ℕ) : ℝ) ^ (w + 2) *
        (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4 + (((w : ℝ) + 1) / 4 + (-(halfDegree w : ℝ) * b / 4))) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by positivity))
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
        (by positivity)
    _ = _ := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring

/-! ### Width cold kernels and rows -/

/-- The class form of `weightedWidthColdKernel`. No normalizer divides it. -/
def classWidthColdKernel (s b w : ℕ) (D α : ℝ) : ℝ :=
  classWidthPointingRatio s b w * D * (2 : ℝ) ^ (α * b)

theorem classWidthColdKernel_nonneg (s b w : ℕ) {D α : ℝ} (hD : 0 ≤ D) :
    0 ≤ classWidthColdKernel s b w D α := by
  unfold classWidthColdKernel
  exact mul_nonneg (mul_nonneg (classWidthPointingRatio_nonneg s b w) hD) (by positivity)

theorem classWidthColdKernel_mul_left (s b w : ℕ) (c D α : ℝ) :
    classWidthColdKernel s b w (c * D) α = c * classWidthColdKernel s b w D α := by
  unfold classWidthColdKernel
  ring

/-- The class form of `weightedWidthColdKernel_eventually`. -/
theorem classWidthColdKernel_eventually (s w : ℕ) {D α : ℝ}
    (hD : 0 ≤ D) (hgap : α < (halfDegree w : ℝ) / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℕ in atTop,
      classWidthColdKernel s b w D α ≤
        C * (2 : ℝ) ^ (-(((halfDegree w : ℝ) / 4 - α) / 2) * b) := by
  let δ : ℝ := (halfDegree w : ℝ) / 4 - α
  let A : ℝ := ((2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * 3 ^ s) *
    (eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (((w : ℝ) + 1) / 4)) * D
  have hδ : 0 < δ := sub_pos.mpr hgap
  have hφ := euler_positive
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hbound (b : ℕ) : classWidthColdKernel s b w D α ≤
      A * ((b + w + 1 : ℕ) : ℝ) ^ (w + 2) * (2 : ℝ) ^ (-δ * b) := by
    unfold classWidthColdKernel
    calc
      _ ≤ (((2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * 3 ^ s) *
          ((eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (((w : ℝ) + 1) / 4)) *
          ((b + w + 1 : ℕ) : ℝ) ^ (w + 2) * (2 : ℝ) ^ (-(halfDegree w : ℝ) * b / 4))) *
          D * (2 : ℝ) ^ (α * b) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (classWidthPointingRatio_le s b w) hD) (by positivity)
      _ = _ := by
        have he : -δ * b = -(halfDegree w : ℝ) * b / 4 + α * b := by dsimp [δ]; ring
        rw [he, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        dsimp [A]
        ring
  refine ⟨A * ((w + 2 : ℕ) : ℝ) ^ (w + 2) + 1, by positivity, ?_⟩
  filter_upwards [eventually_shifted_natpow_mul_exponential_le (w + 1) (w + 2) hδ] with b hb
  have hs : b + (w + 1) = b + w + 1 := by omega
  rw [hs] at hb
  calc
    _ ≤ A * (((b + w + 1 : ℕ) : ℝ) ^ (w + 2) * (2 : ℝ) ^ (-δ * b)) := by
      simpa only [mul_assoc] using hbound b
    _ ≤ A * (((w + 2 : ℕ) : ℝ) ^ (w + 2) * (2 : ℝ) ^ (-(δ / 2) * b)) :=
      mul_le_mul_of_nonneg_left hb hA
    _ ≤ _ := by
      dsimp [δ]
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
        (-(((halfDegree w : ℝ) / 4 - α) / 2) * b)]

theorem classWidthColdKernel_shifted_sum (s : ℕ) {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (D α : ι → ℝ) (hD : ∀ i, 0 ≤ D i)
    (hgap : ∀ i, α i < (halfDegree (w i) : ℝ) / 4) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      (∑ i, classWidthColdKernel s (n - w i) (w i) (D i) (α i)) ≤
        C * (2 : ℝ) ^ (-κ * (n : ℝ)) := by
  have h := fusion_finite_shifted_decay
    (fun i b => classWidthColdKernel s b (w i) (D i) (α i)) w 1 (fun i => ?_)
  · simpa using h
  · obtain ⟨C, hC, hb⟩ := classWidthColdKernel_eventually s (w i) (hD i) (hgap i)
    exact ⟨C, ((halfDegree (w i) : ℝ) / 4 - α i) / 2, hC,
      div_pos (sub_pos.mpr (hgap i)) (by norm_num), by simpa using hb⟩

/-- The class form of `weightedWidthColdRow`. -/
def classWidthColdRow (s : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℕ)
    (D α : ι → ℝ) (n b : ℕ) : ℝ :=
  ∑ i, if b + w i = n then classWidthColdKernel s b (w i) (D i) (α i) else 0

theorem classWidthColdRow_nonneg (s : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℕ)
    (D α : ι → ℝ) (hD : ∀ i, 0 ≤ D i) (n b : ℕ) :
    0 ≤ classWidthColdRow s w D α n b := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact classWidthColdKernel_nonneg s b (w i) (hD i)
  · exact le_rfl

theorem classWidthColdRow_forward (s : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℕ)
    (D α : ι → ℝ) (hw : ∀ i, 0 < w i) {n b : ℕ} (hnb : n ≤ b) :
    classWidthColdRow s w D α n b = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hi : b + w i ≠ n := by have := hw i; omega
  simp only [if_neg hi]

theorem classWidthColdRow_weighted_sum (s : ℕ) {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (D α : ι → ℝ) (hw : ∀ i, 0 < w i)
    (f : ℕ → ℝ) (n : ℕ) (hn : ∀ i, w i ≤ n) :
    ∑ b ∈ Finset.range n, classWidthColdRow s w D α n b * f b =
      ∑ i, classWidthColdKernel s (n - w i) (w i) (D i) (α i) * f (n - w i) := by
  simp only [classWidthColdRow, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hi : n - w i < n := by have := hw i; have := hn i; omega
  rw [Finset.sum_eq_single (n - w i)]
  · rw [if_pos (Nat.sub_add_cancel (hn i))]
  · intro b _ hb
    have hne : b + w i ≠ n := by omega
    simp [hne]
  · simp [Finset.mem_range.mpr hi]

theorem classWidthColdRow_decay (s : ℕ) {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (D α : ι → ℝ) (hw : ∀ i, 0 < w i) (hD : ∀ i, 0 ≤ D i)
    (hgap : ∀ i, α i < (halfDegree (w i) : ℝ) / 4) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ b ∈ Finset.range n, classWidthColdRow s w D α n b ≤
        C * (2 : ℝ) ^ (-κ * (n : ℝ)) := by
  obtain ⟨C, κ, hC, hκ, hb⟩ := classWidthColdKernel_shifted_sum s w D α hD hgap
  refine ⟨C, κ, hC, hκ, ?_⟩
  filter_upwards [hb, Filter.eventually_all.mpr (fun i => eventually_ge_atTop (w i))]
    with n hn hwidth
  have he := classWidthColdRow_weighted_sum s w D α hw (fun _ => 1) n hwidth
  simpa only [mul_one] using he.le.trans (by simpa only [mul_one] using hn)

/-! ### Fusion families with a uniform epimorphism count -/

theorem familyClassSum_widthCanonical (s : ℕ) {w n : ℕ} (U : Subgroup (Equiv.Perm (Fin w)))
    (hn : w ≤ n) (P : Subgroup (U × Equiv.Perm (Fin (n - w))) → Prop) :
    familyClassSum s (FusionWidthCanonicalFamily U hn P) =
      familyClassSum s (FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P)) :=
  familyClassSum_relabel s _ _

theorem finsum_comm_of_finite {A B : Type*} [Finite A] [Finite B] (f : A → B → ℝ) :
    ∑ᶠ a, ∑ᶠ b, f a b = ∑ᶠ b, ∑ᶠ a, f a b := by
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  simp only [finsum_eq_sum_of_fintype]
  exact Finset.sum_comm

local instance subgroupFinite {G : Type*} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective

/-- A fusion family whose surviving epimorphisms, summed over the axes, number at most `X` for
every source. -/
theorem fusionOrbitFamily_classRatio_le_of_epiSum {w b : ℕ} (U : Subgroup (Equiv.Perm (Fin w)))
    (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop) (hP : FusionOrbitNatural U P) (s : ℕ)
    (X : ℝ) (hX : ∀ J : Subgroup (Equiv.Perm (Fin b)),
      (∑ᶠ N : {N : Subgroup U // N.Normal}, fusionSurvivingEpiCount U P N J) ≤ X) :
    familyClassSum s (FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P)) /
        classBenchmark s (b + w) ≤
      classWidthPointingRatio s b w * ((Nat.card U : ℝ) ^ s * X) * classMomentRatio s b := by
  have h1 := fusionOrbitFamily_classSum_le U P hP s
  have h2 : (∑ᶠ N : {N : Subgroup U // N.Normal}, ∑ᶠ J : Subgroup (Equiv.Perm (Fin b)),
      classTerm s J * fusionClassSurvivingCount U P hP N J) ≤ X * classMoment s b := by
    calc
      _ ≤ ∑ᶠ N : {N : Subgroup U // N.Normal}, ∑ᶠ J : Subgroup (Equiv.Perm (Fin b)),
          classTerm s J * fusionSurvivingEpiCount U P N J :=
        finsum_le_finsum_of_le fun N => finsum_le_finsum_of_le fun J =>
          mul_le_mul_of_nonneg_left (fusionClassSurvivingCount_le_epiCount U P hP N J)
            (classTerm_nonneg s J)
      _ = ∑ᶠ J : Subgroup (Equiv.Perm (Fin b)), classTerm s J *
          ∑ᶠ N : {N : Subgroup U // N.Normal}, fusionSurvivingEpiCount U P N J := by
        rw [finsum_comm_of_finite]
        exact finsum_congr fun J => (mul_finsum _ _).symm
      _ ≤ ∑ᶠ J : Subgroup (Equiv.Perm (Fin b)), classTerm s J * X :=
        finsum_le_finsum_of_le fun J => mul_le_mul_of_nonneg_left (hX J) (classTerm_nonneg s J)
      _ = X * classMoment s b := by
        unfold classMoment
        rw [mul_finsum]
        exact finsum_congr fun J => mul_comm _ _
  have hB := classBenchmark_pos s b
  have hB' := classBenchmark_pos s (b + w)
  calc
    _ ≤ ((Nat.card U : ℝ) ^ s * (X * classMoment s b)) / classBenchmark s (b + w) :=
      div_le_div_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hB'.le
    _ = _ := by
      unfold classWidthPointingRatio classMomentRatio
      field_simp

end SymmetricSubgroupAsymptotics

end
