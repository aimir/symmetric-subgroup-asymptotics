module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassWidthKernels
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassForwardEstimates
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassMenuRecurrence
public import SymmetricSubgroupAsymptotics.OrderMoments.GrowingQuotientOrderEstimate

@[expose] public section

/-!
# Growing quotient menus against the class benchmark

The class form of `GrowingQuotientOrderEstimate`. The cold part uses the class width kernels,
whose pointing ratio has the quadratic bound of the weighted one
(`classWidthPointingRatio_quadratic_le`). The hot part bounds the class moment of `Φ^q` by the
order moment (`classTerm_le_card_pow`) and divides by the class benchmark, whose inverse has the
bound of the factorial pointing (`inv_classBenchmark_hot_le`).

No normalizer divides the class kernels. The coefficients carry `|U|^s` instead, and both factors
are at most `w^w`, so the mass bound of the order menu gives the class one
(`growingMenuMassBound_classCoefficient`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

open OrderMoments

attribute [local instance] subgroupFinite

/-! ### The quadratic class pointing bound -/

/-- The class form of `weightedWidthPointingRatio_quadratic_le`. -/
theorem classWidthPointingRatio_quadratic_le (s b w : ℕ) :
    classWidthPointingRatio s b w ≤
      weightedPointingConstant s *
        (eulerProduct⁻¹ ^ 2 * ((b + w + 1 : ℕ) : ℝ) ^ (w + 2) *
          (2 : ℝ) ^ (-(halfDegree w : ℝ) * b / 4 -
            (halfDegree w : ℝ) ^ 2 / 4 + (halfDegree w : ℝ) / 4 + 1 / 4)) := by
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
      -(halfDegree w : ℝ) * b / 4 - (halfDegree w : ℝ) ^ 2 / 4 +
        (halfDegree w : ℝ) / 4 + 1 / 4 := by
    have hhtR : (halfDegree w : ℝ) ≤ (t : ℝ) := by exact_mod_cast hht
    have hkbR : (b : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hkb
    have hr0 : (0 : ℝ) ≤ halfDegree w := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hhtR) (show 0 ≤ (k : ℝ) by positivity),
      mul_nonneg hr0 (sub_nonneg.mpr hkbR),
      mul_nonneg (sub_nonneg.mpr hhtR) (add_nonneg hr0 (show 0 ≤ (t : ℝ) by positivity))]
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
        (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4 + (-(halfDegree w : ℝ) * b / 4 -
          (halfDegree w : ℝ) ^ 2 / 4 + (halfDegree w : ℝ) / 4 + 1 / 4)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by positivity))
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
        (by positivity)
    _ = _ := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      unfold weightedPointingConstant
      ring

/-- The class form of `weightedWidthColdKernel_quadratic_le`. -/
theorem classWidthColdKernel_quadratic_le (s b w : ℕ) {D α : ℝ} (hD : 0 ≤ D) :
    classWidthColdKernel s b w D α ≤
      eulerProduct⁻¹ ^ 2 * ((b + w + 1 : ℕ) : ℝ) ^ (w + 2) *
        (weightedPointingConstant s * D) *
        (2 : ℝ) ^ (-(halfDegree w : ℝ) * b / 4 -
          (halfDegree w : ℝ) ^ 2 / 4 + (halfDegree w : ℝ) / 4 + 1 / 4 +
          α * b) := by
  unfold classWidthColdKernel
  have h := Real.rpow_add (by norm_num : (0 : ℝ) < 2) (-(halfDegree w : ℝ) * b / 4 -
    (halfDegree w : ℝ) ^ 2 / 4 + (halfDegree w : ℝ) / 4 + 1 / 4) (α * b)
  calc
    _ ≤ (weightedPointingConstant s *
          (eulerProduct⁻¹ ^ 2 * ((b + w + 1 : ℕ) : ℝ) ^ (w + 2) *
            (2 : ℝ) ^ (-(halfDegree w : ℝ) * b / 4 -
              (halfDegree w : ℝ) ^ 2 / 4 + (halfDegree w : ℝ) / 4 + 1 / 4))) *
        D * (2 : ℝ) ^ (α * b) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (classWidthPointingRatio_quadratic_le s b w) hD)
        (by positivity)
    _ = _ := by
      rw [h]
      ring

/-! ### Cold width sums and rows -/

/-- The class form of `weightedGrowingColdWidthSum`. -/
def classGrowingColdWidthSum {ι : Type*} [Fintype ι]
    (s b w : ℕ) (D : ι → ℕ → ℝ) (α : ι → ℝ) : ℝ :=
  ∑ i, classWidthColdKernel s b w (D i b) (α i)

theorem classGrowingColdWidthSum_nonneg {ι : Type*} [Fintype ι]
    (s b w : ℕ) (D : ι → ℕ → ℝ) (α : ι → ℝ) (hD : ∀ i b, 0 ≤ D i b) :
    0 ≤ classGrowingColdWidthSum s b w D α := by
  unfold classGrowingColdWidthSum
  exact Finset.sum_nonneg fun i _ => classWidthColdKernel_nonneg s b w (hD i b)

/-- The class form of `weightedGrowingColdWidthSum_le`. -/
theorem classGrowingColdWidthSum_le
    {ι : Type*} [Fintype ι]
    {ρ : ℝ} (s n w : ℕ) (D : ι → ℕ → ℝ) (α : ι → ℝ)
    (hρ : 0 < ρ) (hρ8 : ρ ≤ 1 / 8)
    (hw : 3 ≤ w) (hwn : w ≤ n)
    (hD : ∀ i b, 0 ≤ D i b)
    (hgap : ∀ i, α i ≤ (halfDegree w : ℝ) / 4 - ρ * w / 4)
    (hoverhead :
      eulerProduct⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (w + 2)) *
          (2 : ℝ) ^ ((halfDegree w : ℝ) / 4 + 1 / 4) *
          (∑ i, weightedPointingConstant s * D i (n - w)) ≤
        (2 : ℝ) ^ (ρ * w * n / 16)) :
    classGrowingColdWidthSum s (n - w) w D α ≤ (2 : ℝ) ^ (-ρ * w * n / 8) := by
  let r := halfDegree w
  let b := n - w
  let K := weightedPointingConstant s
  have hK : 0 ≤ K := weightedPointingConstant_nonneg s
  have hbcast : (b : ℝ) = (n : ℝ) - w := by
    dsimp [b]
    rw [Nat.cast_sub hwn]
  have hentry (i : ι) :
      classWidthColdKernel s b w (D i b) (α i) ≤
        (eulerProduct⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (w + 2)) * (K * D i b)) *
            (2 : ℝ) ^ (-ρ * w * b / 4 - (r : ℝ) ^ 2 / 4 + (r : ℝ) / 4 + 1 / 4) := by
    have hkernel := classWidthColdKernel_quadratic_le s b w (hD i b) (α := α i)
    have hn : b + w = n := Nat.sub_add_cancel hwn
    have hexp :
        -(r : ℝ) * b / 4 - (r : ℝ) ^ 2 / 4 + (r : ℝ) / 4 + 1 / 4 + α i * b ≤
          -ρ * w * b / 4 - (r : ℝ) ^ 2 / 4 + (r : ℝ) / 4 + 1 / 4 := by
      have hgapb := mul_le_mul_of_nonneg_right (hgap i) (show (0 : ℝ) ≤ b by positivity)
      dsimp [r]
      nlinarith
    rw [hn] at hkernel
    exact hkernel.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
      (mul_nonneg
        (mul_nonneg (pow_nonneg (inv_nonneg.mpr euler_positive.le) 2) (by positivity))
        (mul_nonneg hK (hD i b))))
  have hsum : classGrowingColdWidthSum s b w D α ≤
      (eulerProduct⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (w + 2)) * (∑ i, K * D i b)) *
          (2 : ℝ) ^ (-ρ * w * b / 4 - (r : ℝ) ^ 2 / 4 + (r : ℝ) / 4 + 1 / 4) := by
    unfold classGrowingColdWidthSum
    calc
      _ ≤ ∑ i, (eulerProduct⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (w + 2)) * (K * D i b)) *
            (2 : ℝ) ^ (-ρ * w * b / 4 - (r : ℝ) ^ 2 / 4 + (r : ℝ) / 4 + 1 / 4) :=
        Finset.sum_le_sum fun i _ => hentry i
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hsplit :
      (eulerProduct⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (w + 2)) * (∑ i, K * D i b)) *
          (2 : ℝ) ^ (-ρ * w * b / 4 - (r : ℝ) ^ 2 / 4 + (r : ℝ) / 4 + 1 / 4) =
      (eulerProduct⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (w + 2)) *
        (2 : ℝ) ^ ((r : ℝ) / 4 + 1 / 4) * (∑ i, K * D i b)) *
        (2 : ℝ) ^ (-ρ * w * b / 4 - (r : ℝ) ^ 2 / 4) := by
    rw [show -ρ * (w : ℝ) * b / 4 - (r : ℝ) ^ 2 / 4 + r / 4 + 1 / 4 =
      (r / 4 + 1 / 4) + (-ρ * w * b / 4 - r ^ 2 / 4) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    ring
  have hoverhead' :
      eulerProduct⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (w + 2)) *
          (2 : ℝ) ^ ((r : ℝ) / 4 + 1 / 4) * (∑ i, K * D i b) ≤
        (2 : ℝ) ^ (ρ * w * n / 16) := by
    simpa only [r, b, K] using hoverhead
  have hmain : classGrowingColdWidthSum s b w D α ≤
      (2 : ℝ) ^ (ρ * w * n / 16) * (2 : ℝ) ^ (-ρ * w * b / 4 - (r : ℝ) ^ 2 / 4) := by
    apply hsum.trans
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hoverhead' (by positivity)
  have hwr : w ≤ 3 * r := by
    dsimp [r, halfDegree]
    omega
  have hwrR : (w : ℝ) ≤ 3 * r := by exact_mod_cast hwr
  have hsq : 3 * (w : ℝ) ^ 2 ≤ 32 * (r : ℝ) ^ 2 := by
    have hw0 : (0 : ℝ) ≤ w := by positivity
    have hr0 : (0 : ℝ) ≤ r := by positivity
    nlinarith [sq_nonneg (3 * (r : ℝ) - w)]
  have hρ0 : 0 ≤ ρ := hρ.le
  have hnterm : 0 ≤ ρ * w * ((n : ℝ) - w) :=
    mul_nonneg (mul_nonneg hρ0 (by positivity)) (sub_nonneg.mpr (by exact_mod_cast hwn))
  have hexp :
      ρ * w * n / 16 + (-ρ * w * b / 4 - (r : ℝ) ^ 2 / 4) ≤ -ρ * w * n / 8 := by
    rw [hbcast]
    nlinarith
  calc
    _ ≤ (2 : ℝ) ^ (ρ * w * n / 16) * (2 : ℝ) ^ (-ρ * w * b / 4 - (r : ℝ) ^ 2 / 4) := hmain
    _ = (2 : ℝ) ^ (ρ * w * n / 16 + (-ρ * w * b / 4 - (r : ℝ) ^ 2 / 4)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

/-! ### The class hot kernel -/

/-- The inverse class benchmark has the bound of the factorial pointing. -/
theorem inv_classBenchmark_hot_le (s n : ℕ) :
    1 / classBenchmark s n ≤
      eulerProduct⁻¹ * (((n + 1 : ℕ) : ℝ) ^ n) *
        (2 : ℝ) ^ (-(n : ℝ) ^ 2 / 16 + 5 * (n : ℝ) / 8 + 1 / 4) := by
  have h := fusionWidthHot_pointing_denominator_le 0 n
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, zero_add] at h
  exact (inv_classBenchmark_le s n).trans h

/-- The class hot kernel: the order moment at the graph degree against the class benchmark. -/
def classGrowingHotKernel (s b w v : ℕ) (D η δ c : ℝ) : ℝ :=
  (1 / classBenchmark s (b + w)) * D *
    (2 : ℝ) ^ (η * b - ((growingQuotientMoment δ (v : ℝ) (b : ℝ) : ℝ) - 1) * c * b) *
    orderMoment s (growingQuotientGraphDegree δ b v)

theorem classGrowingHotKernel_nonneg (s b w v : ℕ) {D η δ c : ℝ} (hD : 0 ≤ D) :
    0 ≤ classGrowingHotKernel s b w v D η δ c := by
  unfold classGrowingHotKernel
  have := classBenchmark_pos s (b + w)
  have hm : 0 ≤ orderMoment s (growingQuotientGraphDegree δ b v) := by
    rw [orderMoment_eq_fintype_sum]
    positivity
  positivity

/-- The class form of `growingQuotientHotKernel_le`, with no divisor. -/
theorem classGrowingHotKernel_le
    (s b w v : ℕ) {D ρ δ η c ε : ℝ}
    (hD : 0 ≤ D)
    (hρ : 0 < ρ) (hρ8 : ρ ≤ 1 / 8)
    (hδ : 0 ≤ δ) (hv : 0 < v)
    (hratio : ρ / 2 ≤ δ / (v : ℝ))
    (hvupper : (v : ℝ) ≤ (1 - 4 * ρ) * w)
    (hδlower : ρ * w / 2 ≤ δ)
    (hmargin : η + c - w / 8 ≤ -δ / 2)
    (hc : c = (v : ℝ) / 8 + δ / 2)
    (hs : orderMoment s (growingQuotientGraphDegree δ b v) ≤
      (2 : ℝ) ^ ((1 / 16 + ε) * (growingQuotientGraphDegree δ b v : ℝ) ^ 2)) :
    classGrowingHotKernel s b w v D η δ c ≤
      eulerProduct⁻¹ * (((b + w + 1 : ℕ) : ℝ) ^ (b + w)) * D *
        (2 : ℝ) ^ (-(ρ ^ 2) * ((b + w : ℕ) : ℝ) ^ 2 / 4 +
          ε * (growingQuotientGraphDegree δ b v : ℝ) ^ 2 +
          5 * ((b + w : ℕ) : ℝ) / 8 + 1 / 4) := by
  let q := growingQuotientMoment δ (v : ℝ) (b : ℝ)
  let M := growingQuotientGraphDegree δ b v
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have hmain := growingQuotient_hot_exponent_le
    (ρ := ρ) (δ := δ) (v := (v : ℝ)) (b := (b : ℝ)) (w := (w : ℝ))
    (η := η) (a := c) hρ hρ8 hδ (by positivity) (by positivity) hvR
    hratio hvupper hδlower hmargin hc
  have hdegree : (M : ℝ) = (b : ℝ) + (q : ℝ) * (v : ℝ) := by
    dsimp [M, growingQuotientGraphDegree, q]
    push_cast
    ring
  have hexp :
      -((b + w : ℕ) : ℝ) ^ 2 / 16 +
          5 * ((b + w : ℕ) : ℝ) / 8 + 1 / 4 +
          (η * b - ((q : ℝ) - 1) * c * b) +
          (1 / 16 + ε) * (M : ℝ) ^ 2 ≤
        -(ρ ^ 2) * ((b + w : ℕ) : ℝ) ^ 2 / 4 +
          ε * (M : ℝ) ^ 2 + 5 * ((b + w : ℕ) : ℝ) / 8 + 1 / 4 := by
    rw [hdegree]
    push_cast at hmain ⊢
    nlinarith
  have hpoint := inv_classBenchmark_hot_le s (b + w)
  unfold classGrowingHotKernel
  change (1 / classBenchmark s (b + w)) * D *
      (2 : ℝ) ^ (η * b - ((q : ℝ) - 1) * c * b) * orderMoment s M ≤ _
  calc
    _ ≤ ((1 / classBenchmark s (b + w)) * D *
        (2 : ℝ) ^ (η * b - ((q : ℝ) - 1) * c * b)) *
          (2 : ℝ) ^ ((1 / 16 + ε) * (M : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hs (by
        have hbench := classBenchmark_pos s (b + w)
        positivity)
    _ ≤ (eulerProduct⁻¹ * (((b + w + 1 : ℕ) : ℝ) ^ (b + w)) *
          (2 : ℝ) ^ (-((b + w : ℕ) : ℝ) ^ 2 / 16 +
            5 * ((b + w : ℕ) : ℝ) / 8 + 1 / 4)) * D *
        (2 : ℝ) ^ (η * b - ((q : ℝ) - 1) * c * b) *
        (2 : ℝ) ^ ((1 / 16 + ε) * (M : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpoint hD) (by positivity)) (by positivity)
    _ = eulerProduct⁻¹ * (((b + w + 1 : ℕ) : ℝ) ^ (b + w)) * D *
        (2 : ℝ) ^
          (-((b + w : ℕ) : ℝ) ^ 2 / 16 +
            5 * ((b + w : ℕ) : ℝ) / 8 + 1 / 4 +
            (η * b - ((q : ℝ) - 1) * c * b) +
            (1 / 16 + ε) * (M : ℝ) ^ 2) := by
      have hm (x y z C E : ℝ) :
          (C * (2 : ℝ) ^ x) * E * (2 : ℝ) ^ y * (2 : ℝ) ^ z =
            (C * E) * (2 : ℝ) ^ (x + y + z) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        ring
      exact hm _ _ _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
      (mul_nonneg (mul_nonneg (inv_nonneg.mpr euler_positive.le) (by positivity)) hD)

section Menu

variable {ι : ℕ → Type*} [∀ w, Fintype (ι w)]

/-! ### Rows and totals -/

/-- The class form of `weightedGrowingColdRow`. -/
def classGrowingColdRow (s w₀ : ℕ) (D : ∀ w, ι w → ℕ → ℝ) (α : ∀ w, ι w → ℝ)
    (n b : ℕ) : ℝ :=
  ∑ w ∈ Finset.Ico w₀ (n + 1),
    if b + w = n then classGrowingColdWidthSum s b w (D w) (α w) else 0

theorem classGrowingColdRow_nonneg (s w₀ : ℕ) (D : ∀ w, ι w → ℕ → ℝ) (α : ∀ w, ι w → ℝ)
    (hD : ∀ w i b, 0 ≤ D w i b) (n b : ℕ) :
    0 ≤ classGrowingColdRow s w₀ D α n b := by
  unfold classGrowingColdRow
  apply Finset.sum_nonneg
  intro w _
  split_ifs
  · exact classGrowingColdWidthSum_nonneg s b w (D w) (α w) (hD w)
  · exact le_rfl

/-- The class form of `weightedGrowingColdRow_weighted_sum`. -/
theorem classGrowingColdRow_weighted_sum (s w₀ : ℕ) (hw₀ : 1 ≤ w₀)
    (D : ∀ w, ι w → ℕ → ℝ) (α : ∀ w, ι w → ℝ) (a : ℕ → ℝ) (n : ℕ) :
    (∑ b ∈ Finset.range n, classGrowingColdRow s w₀ D α n b * a b) =
      ∑ w ∈ Finset.Ico w₀ (n + 1),
        classGrowingColdWidthSum s (n - w) w (D w) (α w) * a (n - w) := by
  unfold classGrowingColdRow
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  have hww := Finset.mem_Ico.mp hw
  have hwn : w ≤ n := by omega
  have hb : n - w < n := by omega
  rw [Finset.sum_eq_single (n - w)]
  · rw [if_pos (Nat.sub_add_cancel hwn)]
  · intro b _ hne
    rw [if_neg (show b + w ≠ n from fun h => hne (by omega))]
  · simp only [Finset.mem_range, hb, not_true_eq_false, false_implies]

/-- The class form of `weightedGrowingColdRow_sum_le`. -/
theorem classGrowingColdRow_sum_le
    {ρ : ℝ} (s w₀ n : ℕ) (D : ∀ w, ι w → ℕ → ℝ) (α : ∀ w, ι w → ℝ)
    (hρ : 0 < ρ) (hρ8 : ρ ≤ 1 / 8) (hw₀ : 3 ≤ w₀)
    (hD : ∀ w i b, 0 ≤ D w i b)
    (hgap : ∀ w i, α w i ≤ (halfDegree w : ℝ) / 4 - ρ * w / 4)
    (hoverhead : ∀ w, w ∈ Finset.Ico w₀ (n + 1) →
      eulerProduct⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (w + 2)) *
          (2 : ℝ) ^ ((halfDegree w : ℝ) / 4 + 1 / 4) *
          (∑ i, weightedPointingConstant s * D w i (n - w)) ≤
        (2 : ℝ) ^ (ρ * w * n / 16))
    (hratio : (2 : ℝ) ^ (-ρ * n / 8) ≤ 1 / 2) :
    (∑ b ∈ Finset.range n, classGrowingColdRow s w₀ D α n b) ≤
      2 * (2 : ℝ) ^ (-ρ * w₀ * n / 8) := by
  have hsum := classGrowingColdRow_weighted_sum s w₀ (by omega) D α (fun _ => 1) n
  simp only [mul_one] at hsum
  rw [hsum]
  let x : ℝ := (2 : ℝ) ^ (-ρ * n / 8)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x < 1 := hratio.trans_lt (by norm_num)
  have hwidth (w : ℕ) (hw : w ∈ Finset.Ico w₀ (n + 1)) :
      classGrowingColdWidthSum s (n - w) w (D w) (α w) ≤ x ^ w := by
    have hww := Finset.mem_Ico.mp hw
    have hwn : w ≤ n := by omega
    have hlocal := classGrowingColdWidthSum_le s n w (D w) (α w)
      hρ hρ8 (hw₀.trans hww.1) hwn (hD w) (hgap w) (hoverhead w hw)
    apply hlocal.trans_eq
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hgeom := geom_sum_Ico_le_of_lt_one (x := x) (m := w₀) (n := n + 1) hx0 hx1
  have hden : (1 - x)⁻¹ ≤ 2 := by
    have hhalf : (1 / 2 : ℝ) ≤ 1 - x := by linarith
    have hpos : 0 < 1 - x := sub_pos.mpr hx1
    rw [inv_le_iff_one_le_mul₀' hpos]
    nlinarith
  calc
    _ ≤ ∑ w ∈ Finset.Ico w₀ (n + 1), x ^ w := Finset.sum_le_sum fun w hw => hwidth w hw
    _ ≤ x ^ w₀ / (1 - x) := hgeom
    _ = x ^ w₀ * (1 - x)⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ x ^ w₀ * 2 := mul_le_mul_of_nonneg_left hden (pow_nonneg hx0 _)
    _ = 2 * (2 : ℝ) ^ (-ρ * w₀ * n / 8) := by
      have hp : x ^ w₀ = (2 : ℝ) ^ (-ρ * w₀ * n / 8) := by
        dsimp [x]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      rw [hp]
      ring

/-- The sum of the class hot kernels over all retained widths and certificates. -/
def classGrowingHotTotal (s w₀ n : ℕ) (D : ∀ w, ι w → ℕ → ℝ)
    (v : ∀ w, ι w → ℕ) (η δ c : ∀ w, ι w → ℝ) : ℝ :=
  ∑ w ∈ Finset.Ico w₀ (n + 1), ∑ i,
    classGrowingHotKernel s (n - w) w (v w i) (D w i (n - w)) (η w i) (δ w i) (c w i)

/-- The class form of `growingQuotientHotTotal_le`. -/
theorem classGrowingHotTotal_le
    (s : ℕ) {ρ ε : ℝ} (w₀ n : ℕ)
    (D : ∀ w, ι w → ℕ → ℝ) (v : ∀ w, ι w → ℕ) (η δ c : ∀ w, ι w → ℝ)
    (hρ : 0 < ρ) (hρ8 : ρ ≤ 1 / 8) (hε : 0 ≤ ε)
    (hD : ∀ w i b, 0 ≤ D w i b)
    (hδ : ∀ w i, 0 ≤ δ w i) (hv : ∀ w i, 0 < v w i)
    (hratio : ∀ w i, ρ / 2 ≤ δ w i / (v w i : ℝ))
    (hvupper : ∀ w i, (v w i : ℝ) ≤ (1 - 4 * ρ) * w)
    (hδlower : ∀ w i, ρ * w / 2 ≤ δ w i)
    (hmargin : ∀ w i, η w i + c w i - w / 8 ≤ -δ w i / 2)
    (hc : ∀ w i, c w i = (v w i : ℝ) / 8 + δ w i / 2)
    (hδupper : ∀ w i, δ w i ≤ (w : ℝ) / 8)
    (hvlower : ∀ w i, ρ * w ≤ (v w i : ℝ))
    (hvwidth : ∀ w i, (v w i : ℝ) ≤ w)
    (hεbound : ε * (1 + 1 / (2 * ρ)) ^ 2 ≤ ρ ^ 2 / 16)
    (hs : ∀ w, w ∈ Finset.Ico w₀ (n + 1) → ∀ i,
      orderMoment s (growingQuotientGraphDegree (δ w i) (n - w) (v w i)) ≤
        (2 : ℝ) ^ ((1 / 16 + ε) *
          (growingQuotientGraphDegree (δ w i) (n - w) (v w i) : ℝ) ^ 2))
    (hoverhead :
      eulerProduct⁻¹ * (((n + 1 : ℕ) : ℝ) ^ n) *
          (2 : ℝ) ^ (5 * (n : ℝ) / 8 + 1 / 4) *
          (∑ w ∈ Finset.Ico w₀ (n + 1), ∑ i, D w i (n - w)) ≤
        (2 : ℝ) ^ (ρ ^ 2 * (n : ℝ) ^ 2 / 16)) :
    classGrowingHotTotal s w₀ n D v η δ c ≤ (2 : ℝ) ^ (-ρ ^ 2 * (n : ℝ) ^ 2 / 8) := by
  let L : ℝ := 1 + 1 / (2 * ρ)
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have hentry (w : ℕ) (hw : w ∈ Finset.Ico w₀ (n + 1)) (i : ι w) :
      classGrowingHotKernel s (n - w) w (v w i) (D w i (n - w)) (η w i) (δ w i) (c w i) ≤
        (eulerProduct⁻¹ * (((n + 1 : ℕ) : ℝ) ^ n) * D w i (n - w)) *
          (2 : ℝ) ^ (-3 * ρ ^ 2 * (n : ℝ) ^ 2 / 16 + 5 * (n : ℝ) / 8 + 1 / 4) := by
    have hww := Finset.mem_Ico.mp hw
    have hwn : w ≤ n := by omega
    have hn : n - w + w = n := Nat.sub_add_cancel hwn
    have hM := growingQuotientGraphDegree_upper (n - w) w (v w i)
      hρ (hδ w i) (hv w i) (hδupper w i) (hvlower w i) (hvwidth w i)
    have hM0 : 0 ≤ (growingQuotientGraphDegree (δ w i) (n - w) (v w i) : ℝ) := by positivity
    have hMn : (growingQuotientGraphDegree (δ w i) (n - w) (v w i) : ℝ) ≤ L * n := by
      have hbcast : ((n - w : ℕ) : ℝ) = (n : ℝ) - w := by rw [Nat.cast_sub hwn]
      dsimp [L] at hM ⊢
      rw [hbcast] at hM
      have hw0 : 0 ≤ (w : ℝ) := by positivity
      have hslope : 0 ≤ 1 / (2 * ρ) := by positivity
      nlinarith [mul_nonneg hslope hw0]
    have hcoarse :
        ε * (growingQuotientGraphDegree (δ w i) (n - w) (v w i) : ℝ) ^ 2 ≤
          ρ ^ 2 * (n : ℝ) ^ 2 / 16 :=
      growingQuotient_coarse_error_le hε hM0 hL0 (by positivity) hMn
        (by simpa only [L] using hεbound)
    have hhot := classGrowingHotKernel_le (D := D w i (n - w)) (ρ := ρ) (δ := δ w i)
      (η := η w i) (c := c w i) (ε := ε)
      s (n - w) w (v w i) (hD w i (n - w))
      hρ hρ8 (hδ w i) (hv w i) (hratio w i) (hvupper w i)
      (hδlower w i) (hmargin w i) (hc w i) (hs w hw i)
    rw [hn] at hhot
    have hexp :
        -(ρ ^ 2) * (n : ℝ) ^ 2 / 4 +
            ε * (growingQuotientGraphDegree (δ w i) (n - w) (v w i) : ℝ) ^ 2 +
            5 * (n : ℝ) / 8 + 1 / 4 ≤
          -3 * ρ ^ 2 * (n : ℝ) ^ 2 / 16 + 5 * (n : ℝ) / 8 + 1 / 4 := by
      linarith
    exact hhot.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
      (mul_nonneg (mul_nonneg (inv_nonneg.mpr euler_positive.le) (by positivity))
        (hD w i _)))
  have hsum : classGrowingHotTotal s w₀ n D v η δ c ≤
      (eulerProduct⁻¹ * (((n + 1 : ℕ) : ℝ) ^ n) *
        (∑ w ∈ Finset.Ico w₀ (n + 1), ∑ i, D w i (n - w))) *
          (2 : ℝ) ^ (-3 * ρ ^ 2 * (n : ℝ) ^ 2 / 16 + 5 * (n : ℝ) / 8 + 1 / 4) := by
    unfold classGrowingHotTotal
    calc
      _ ≤ ∑ w ∈ Finset.Ico w₀ (n + 1), ∑ i,
          (eulerProduct⁻¹ * (((n + 1 : ℕ) : ℝ) ^ n) * D w i (n - w)) *
            (2 : ℝ) ^ (-3 * ρ ^ 2 * (n : ℝ) ^ 2 / 16 + 5 * (n : ℝ) / 8 + 1 / 4) :=
        Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun i _ => hentry w hw i
      _ = ∑ w ∈ Finset.Ico w₀ (n + 1),
          (∑ i, D w i (n - w)) *
            ((eulerProduct⁻¹ * (((n + 1 : ℕ) : ℝ) ^ n)) *
              (2 : ℝ) ^ (-3 * ρ ^ 2 * (n : ℝ) ^ 2 / 16 + 5 * (n : ℝ) / 8 + 1 / 4)) := by
        apply Finset.sum_congr rfl
        intro w _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (∑ w ∈ Finset.Ico w₀ (n + 1), ∑ i, D w i (n - w)) *
          ((eulerProduct⁻¹ * (((n + 1 : ℕ) : ℝ) ^ n)) *
            (2 : ℝ) ^ (-3 * ρ ^ 2 * (n : ℝ) ^ 2 / 16 + 5 * (n : ℝ) / 8 + 1 / 4)) := by
        rw [← Finset.sum_mul]
      _ = _ := by ring
  have hsplit :
      (eulerProduct⁻¹ * (((n + 1 : ℕ) : ℝ) ^ n) *
        (∑ w ∈ Finset.Ico w₀ (n + 1), ∑ i, D w i (n - w))) *
          (2 : ℝ) ^ (-3 * ρ ^ 2 * (n : ℝ) ^ 2 / 16 + 5 * (n : ℝ) / 8 + 1 / 4) =
      (eulerProduct⁻¹ * (((n + 1 : ℕ) : ℝ) ^ n) *
        (2 : ℝ) ^ (5 * (n : ℝ) / 8 + 1 / 4) *
          (∑ w ∈ Finset.Ico w₀ (n + 1), ∑ i, D w i (n - w))) *
        (2 : ℝ) ^ (-3 * ρ ^ 2 * (n : ℝ) ^ 2 / 16) := by
    rw [show -3 * ρ ^ 2 * (n : ℝ) ^ 2 / 16 + 5 * n / 8 + 1 / 4 =
      (5 * n / 8 + 1 / 4) + (-3 * ρ ^ 2 * n ^ 2 / 16) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    ring
  calc
    _ ≤ (eulerProduct⁻¹ * (((n + 1 : ℕ) : ℝ) ^ n) *
        (∑ w ∈ Finset.Ico w₀ (n + 1), ∑ i, D w i (n - w))) *
          (2 : ℝ) ^ (-3 * ρ ^ 2 * (n : ℝ) ^ 2 / 16 + 5 * (n : ℝ) / 8 + 1 / 4) := hsum
    _ = _ := hsplit
    _ ≤ (2 : ℝ) ^ (ρ ^ 2 * (n : ℝ) ^ 2 / 16) * (2 : ℝ) ^ (-3 * ρ ^ 2 * (n : ℝ) ^ 2 / 16) :=
      mul_le_mul_of_nonneg_right hoverhead (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring

/-! ### Mass bounds without a divisor -/

/-- The coefficients of an order menu with a mass bound, times `|U|^s` and the divisor, have a
mass bound with no divisor when both factors are at most `w^w`. -/
theorem growingMenuMassBound_classCoefficient (w₀ : ℕ) (hw₀ : 1 ≤ w₀)
    (D : ∀ w, ι w → ℕ → ℝ) (A U : ∀ w, ι w → ℝ) (s : ℕ)
    (hD : ∀ w i b, 0 ≤ D w i b) (hA : ∀ w i, 0 < A w i)
    (hAw : ∀ w i, A w i ≤ (w : ℝ) ^ w) (hU : ∀ w i, 0 ≤ U w i)
    (hUw : ∀ w i, U w i ≤ (w : ℝ) ^ w)
    (hmass : GrowingMenuMassBound w₀ D A) :
    GrowingMenuMassBound w₀ (fun w i b => U w i ^ s * D w i b) (fun _ _ => (1 : ℝ)) := by
  have hmass' : GrowingMenuMassBound w₀ (fun w i b => D w i b / A w i)
      (fun _ _ => (1 : ℝ)) := by
    intro γ hγ
    filter_upwards [hmass γ hγ] with n hn w hw
    simpa only [div_one] using hn w hw
  apply growingMenuMassBound_of_le w₀ hw₀ (fun w i b => D w i b / A w i) _
    (fun _ _ => (1 : ℝ)) 1 (s + 1) zero_le_one
    (fun w i b => div_nonneg (hD w i b) (hA w i).le) (fun _ _ => one_pos) _ hmass'
  intro w i b
  have hA0 := hA w i
  have hq : 0 ≤ D w i b / A w i := div_nonneg (hD w i b) hA0.le
  have h1 : U w i ^ s ≤ ((w : ℝ) ^ w) ^ s := pow_le_pow_left₀ (hU w i) (hUw w i) s
  have h2 : D w i b = A w i * (D w i b / A w i) := by field_simp
  calc
    U w i ^ s * D w i b = U w i ^ s * A w i * (D w i b / A w i) := by
      rw [mul_assoc, ← h2]
    _ ≤ ((w : ℝ) ^ w) ^ s * (w : ℝ) ^ w * (D w i b / A w i) :=
      mul_le_mul_of_nonneg_right (mul_le_mul h1 (hAw w i) hA0.le (by positivity)) hq
    _ = 1 * (w : ℝ) ^ (w * (s + 1)) * (D w i b / A w i) := by
      rw [one_mul, ← pow_mul, ← pow_add, show w * s + w = w * (s + 1) by ring]

/-! ### The forward estimate -/

/-- The class form of `GrowingQuotientOrderPhysicalBound`. -/
def ClassGrowingPhysicalBound (s : ℕ) (error : ℕ → ℝ) (w₀ : ℕ)
    (D : ∀ w, ι w → ℕ → ℝ) (v : ∀ w, ι w → ℕ) (η δ c α : ∀ w, ι w → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop,
    error n ≤
      classGrowingHotTotal s w₀ n D v η δ c +
      ∑ b ∈ Finset.range n, classGrowingColdRow s w₀ D α n b * classMomentRatio s b

/-- The class form of `growingQuotient_orderForwardEstimate`. -/
noncomputable def growingQuotient_classForwardEstimate (s : ℕ)
    (error : ℕ → ℝ) {ρ : ℝ} (w₀ : ℕ)
    (D : ∀ w, ι w → ℕ → ℝ)
    (v : ∀ w, ι w → ℕ) (η δ c α : ∀ w, ι w → ℝ)
    (hρ : 0 < ρ) (hρ8 : ρ ≤ 1 / 8) (hw₀ : 3 ≤ w₀)
    (hD : ∀ w i b, 0 ≤ D w i b)
    (hp : GrowingQuotientParameterBound ρ v η δ c α)
    (hmass : GrowingMenuMassBound w₀ D (fun _ _ => (1 : ℝ)))
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (hphysical : ClassGrowingPhysicalBound s error w₀ D v η δ c α) :
    ClassForwardEstimate s error := by
  let L : ℝ := 1 + 1 / (2 * ρ)
  let ε : ℝ := ρ ^ 2 / (16 * L ^ 2)
  have hL : 0 < L := by dsimp [L]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεbound : ε * L ^ 2 ≤ ρ ^ 2 / 16 := by
    dsimp [ε]
    field_simp [ne_of_gt hL]
    norm_num
  have h1 : ∀ w (i : ι w), (0 : ℝ) < (fun _ _ => (1 : ℝ)) w i := fun _ _ => one_pos
  have hDK : ∀ w i b, 0 ≤ (fun w i b => weightedPointingConstant s * D w i b) w i b :=
    fun w i b => mul_nonneg (weightedPointingConstant_nonneg s) (hD w i b)
  have hmassK : GrowingMenuMassBound w₀ (fun w i b => weightedPointingConstant s * D w i b)
      (fun _ _ => (1 : ℝ)) :=
    growingMenuMassBound_of_le w₀ (by omega) D _ (fun _ _ => (1 : ℝ))
      (weightedPointingConstant s) 0 (weightedPointingConstant_nonneg s) hD h1
      (fun w i b => by simp) hmass
  have hgraph := eventually_growing_graph_coarse
    (orderMoment s) (fusionCoarseEstimate_orderMoment s hcoarse) w₀ v δ hρ
      (hρ8.trans (by norm_num)) hp.degree_lower hε
  have hcold := growingMenuMass_cold_overhead w₀
    (fun w i b => weightedPointingConstant s * D w i b) (fun _ _ => (1 : ℝ)) hρ hw₀ hDK h1
    hmassK
  have hhot := growingMenuMass_hot_overhead w₀ D (fun _ _ => (1 : ℝ)) hρ hD h1 hmass
  have hratio := eventually_growing_ratio_half hρ
  have hall : ∀ᶠ n : ℕ in atTop,
      error n ≤
        classGrowingHotTotal s w₀ n D v η δ c +
        ∑ b ∈ Finset.range n, classGrowingColdRow s w₀ D α n b * classMomentRatio s b ∧
      (∀ w, w ∈ Finset.Ico w₀ (n + 1) →
        eulerProduct⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (w + 2)) *
            (2 : ℝ) ^ ((halfDegree w : ℝ) / 4 + 1 / 4) *
            (∑ i, weightedPointingConstant s * D w i (n - w)) ≤
          (2 : ℝ) ^ (ρ * w * n / 16)) ∧
      eulerProduct⁻¹ * (((n + 1 : ℕ) : ℝ) ^ n) *
          (2 : ℝ) ^ (5 * (n : ℝ) / 8 + 1 / 4) *
          (∑ w ∈ Finset.Ico w₀ (n + 1), ∑ i, D w i (n - w)) ≤
        (2 : ℝ) ^ (ρ ^ 2 * (n : ℝ) ^ 2 / 16) ∧
      (∀ w, w ∈ Finset.Ico w₀ (n + 1) → ∀ i,
        orderMoment s (growingQuotientGraphDegree (δ w i) (n - w) (v w i)) ≤
          (2 : ℝ) ^ ((1 / 16 + ε) *
            (growingQuotientGraphDegree (δ w i) (n - w) (v w i) : ℝ) ^ 2)) ∧
      (2 : ℝ) ^ (-ρ * n / 8) ≤ 1 / 2 := by
    filter_upwards [hphysical, hcold, hhot, hgraph, hratio] with
      n hphysicaln hcoldn hhotn hgraphn hration
    refine ⟨hphysicaln, fun w hw => ?_, ?_, hgraphn, hration⟩
    · simpa only [div_one] using hcoldn w hw
    · simpa only [div_one] using hhotn
  let witness := eventually_atTop.mp hall
  let N : ℕ := Classical.choose witness
  have hN := Classical.choose_spec witness
  let N₀ := max 1 N
  let rate : ℝ := ρ ^ 2 / 8
  refine
    { scalar := fun n => classGrowingHotTotal s w₀ n D v η δ c
      kernel := classGrowingColdRow s w₀ D α
      threshold := N₀
      rate := rate
      scalarConst := 1
      rowConst := 2
      rate_pos := by dsimp [rate]; positivity
      scalarConst_pos := by norm_num
      rowConst_nonneg := by norm_num
      kernel_nonneg := ?_
      recurrence := ?_
      scalar_decay := ?_
      row_decay := ?_ }
  · intro n _ b _
    exact classGrowingColdRow_nonneg s w₀ D α hD n b
  · intro n hn
    exact (hN n ((le_max_right 1 N).trans hn)).1
  · intro n hn
    have hn1 : 1 ≤ n := (le_max_left 1 N).trans hn
    obtain ⟨_, _, hhotn, hgraphn, _⟩ := hN n ((le_max_right 1 N).trans hn)
    have hscalar := classGrowingHotTotal_le s w₀ n D v η δ c
      hρ hρ8 (show 0 ≤ ε by exact hε.le) hD hp.delta_nonneg
      hp.degree_pos hp.ratio hp.degree_upper hp.delta_lower hp.hot_margin
      hp.threshold_eq hp.delta_upper hp.degree_lower hp.degree_width
      (by simpa only [L] using hεbound) hgraphn hhotn
    calc
      _ ≤ (2 : ℝ) ^ (-ρ ^ 2 * (n : ℝ) ^ 2 / 8) := hscalar
      _ ≤ 1 * (2 : ℝ) ^ (-rate * (n : ℝ)) := by
        rw [one_mul]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        dsimp [rate]
        have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        have hρsq : 0 ≤ ρ ^ 2 := sq_nonneg ρ
        nlinarith [mul_nonneg hρsq
          (mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr hnR))]
  · intro n hn
    obtain ⟨_, hcoldn, _, _, hration⟩ := hN n ((le_max_right 1 N).trans hn)
    have hrow := classGrowingColdRow_sum_le s w₀ n D α hρ hρ8 hw₀
      hD hp.cold_gap hcoldn hration
    have hrate : ρ ^ 2 ≤ ρ * w₀ := by
      have hwR : ρ ≤ (w₀ : ℝ) := by
        have : (3 : ℝ) ≤ w₀ := by exact_mod_cast hw₀
        nlinarith
      nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hwR)]
    calc
      _ ≤ 2 * (2 : ℝ) ^ (-ρ * w₀ * n / 8) := hrow
      _ ≤ 2 * (2 : ℝ) ^ (-rate * (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        dsimp [rate]
        have hn0 : (0 : ℝ) ≤ n := by positivity
        nlinarith [mul_nonneg (sub_nonneg.mpr hrate) hn0]

end Menu

/-! ### Local physical bounds -/

theorem finsum_hot_cold_le {A : Type*} [Finite A] (c f Φ : A → ℝ) {E t M : ℝ}
    (hc : ∀ a, 0 ≤ c a) (hE : 0 ≤ E) (ht : 0 < t) (hΦ : ∀ a, 0 ≤ Φ a)
    (hf : ∀ a, f a ≤ E * Φ a) {q : ℕ} (hq : 1 ≤ q)
    (hmoment : ∑ᶠ a, c a * Φ a ^ q ≤ M) :
    ∑ᶠ a, c a * f a ≤ E / t ^ (q - 1) * M + (∑ᶠ a, c a) * E * t := by
  letI := Fintype.ofFinite A
  simp only [finsum_eq_sum_of_fintype] at hmoment ⊢
  exact weighted_hot_cold_sum_le c f Φ hc hE ht hΦ hf hq hmoment

/-- The class form of `fusionPhysical_growingQuotient_orderKernel_bound`. -/
theorem fusionPhysical_growingQuotient_classKernel_bound
    {R : Type*} [Group R] [Finite R] {w v b : ℕ}
    (U : Subgroup (Equiv.Perm (Fin w)))
    (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop) (hP : FusionOrbitNatural U P) (s : ℕ)
    (ρR : R →* Equiv.Perm (Fin v)) (hρR : Function.Injective ρR)
    (D η δ c : ℝ) (hD : 0 ≤ D)
    (henvelope : ∀ J, fusionCompleteSourceSum U P J ≤
      (D * (2 : ℝ) ^ (η * b)) * completeQuotientWeight (R := R) J) :
    familyClassSum s (FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P)) /
        classBenchmark s (b + w) ≤
      classGrowingHotKernel s b w v ((Nat.card U : ℝ) ^ s * D) η δ c +
        classWidthColdKernel s b w ((Nat.card U : ℝ) ^ s * D) (η + c) * classMomentRatio s b := by
  have hq : 1 ≤ growingQuotientMoment δ (v : ℝ) (b : ℝ) :=
    growingQuotientMoment_pos δ (v : ℝ) (b : ℝ)
  have hE : 0 ≤ D * (2 : ℝ) ^ (η * b) := mul_nonneg hD (by positivity)
  have ht := growingQuotientThreshold_pos c b
  have h1 := fusionOrbitFamily_classSum_le U P hP s
  have hF : ∀ J : Subgroup (Equiv.Perm (Fin b)),
      ∑ᶠ N : {N : Subgroup U // N.Normal}, fusionSurvivingEpiCount U P N J =
        fusionCompleteSourceSum U P J := by
    intro J
    rw [fusionCompleteSourceSum]
    exact finsum_eq_sum_of_fintype _
  have h2 : (∑ᶠ N : {N : Subgroup U // N.Normal}, ∑ᶠ J : Subgroup (Equiv.Perm (Fin b)),
      classTerm s J * fusionClassSurvivingCount U P hP N J) ≤
      ∑ᶠ J : Subgroup (Equiv.Perm (Fin b)), classTerm s J * fusionCompleteSourceSum U P J := by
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
      _ = _ := finsum_congr fun J => by rw [hF J]
  have hmoment : ∑ᶠ J : Subgroup (Equiv.Perm (Fin b)),
      classTerm s J * completeQuotientWeight (R := R) J ^ growingQuotientMoment δ (v : ℝ) (b : ℝ) ≤
      orderMoment s (b + growingQuotientMoment δ (v : ℝ) (b : ℝ) * v) := by
    calc
      _ ≤ ∑ᶠ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s *
          completeQuotientWeight (R := R) J ^ growingQuotientMoment δ (v : ℝ) (b : ℝ) :=
        finsum_le_finsum_of_le fun J => mul_le_mul_of_nonneg_right (ClassMenu.classTerm_le_card_pow s J)
          (pow_nonneg (completeQuotientWeight_nonneg J) _)
      _ = ∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s *
          completeQuotientWeight (R := R) J ^ growingQuotientMoment δ (v : ℝ) (b : ℝ) :=
        finsum_eq_sum_of_fintype _
      _ ≤ _ := completeQuotientWeight_orderMoment_le ρR hρR s b _
  have hsplit := finsum_hot_cold_le (fun J : Subgroup (Equiv.Perm (Fin b)) => classTerm s J)
    (fusionCompleteSourceSum U P) (completeQuotientWeight (R := R)) (classTerm_nonneg s) hE ht
    (completeQuotientWeight_nonneg (R := R)) henvelope hq hmoment
  have hsum : familyClassSum s (FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P)) ≤
      (Nat.card U : ℝ) ^ s *
        (D * (2 : ℝ) ^ (η * b) /
            growingQuotientThreshold c b ^ (growingQuotientMoment δ (v : ℝ) (b : ℝ) - 1) *
          orderMoment s (b + growingQuotientMoment δ (v : ℝ) (b : ℝ) * v) +
        classMoment s b * (D * (2 : ℝ) ^ (η * b)) * growingQuotientThreshold c b) :=
    h1.trans (mul_le_mul_of_nonneg_left (h2.trans hsplit) (by positivity))
  have hn := classBenchmark_pos s (b + w)
  have hb := classBenchmark_pos s b
  have hhot : (Nat.card U : ℝ) ^ s *
      (D * (2 : ℝ) ^ (η * b) /
          growingQuotientThreshold c b ^ (growingQuotientMoment δ (v : ℝ) (b : ℝ) - 1) *
        orderMoment s (b + growingQuotientMoment δ (v : ℝ) (b : ℝ) * v)) /
      classBenchmark s (b + w) =
      classGrowingHotKernel s b w v ((Nat.card U : ℝ) ^ s * D) η δ c := by
    unfold classGrowingHotKernel growingQuotientGraphDegree
    rw [growingQuotientThreshold_pow c b _ hq, Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    field_simp
  have hcold : (Nat.card U : ℝ) ^ s *
      (classMoment s b * (D * (2 : ℝ) ^ (η * b)) * growingQuotientThreshold c b) /
      classBenchmark s (b + w) =
      classWidthColdKernel s b w ((Nat.card U : ℝ) ^ s * D) (η + c) * classMomentRatio s b := by
    unfold growingQuotientThreshold classWidthColdKernel classWidthPointingRatio classMomentRatio
    have hp : (2 : ℝ) ^ (η * b) * (2 : ℝ) ^ (c * b) = (2 : ℝ) ^ ((η + c) * b) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rw [← hp]
    field_simp
  calc
    _ ≤ (Nat.card U : ℝ) ^ s *
        (D * (2 : ℝ) ^ (η * b) /
            growingQuotientThreshold c b ^ (growingQuotientMoment δ (v : ℝ) (b : ℝ) - 1) *
          orderMoment s (b + growingQuotientMoment δ (v : ℝ) (b : ℝ) * v) +
        classMoment s b * (D * (2 : ℝ) ^ (η * b)) * growingQuotientThreshold c b) /
          classBenchmark s (b + w) := div_le_div_of_nonneg_right hsum hn.le
    _ = _ := by rw [mul_add, add_div, hhot, hcold]

section Menu

variable {ι : ℕ → Type*} [∀ w, Fintype (ι w)]

/-- The class form of `GrowingQuotientOrderLocalPhysicalBound`. -/
def ClassGrowingLocalPhysicalBound (s w₀ : ℕ)
    (U : ∀ w, ι w → Subgroup (Equiv.Perm (Fin w)))
    (P : ∀ w (i : ι w) b, Subgroup (U w i × Equiv.Perm (Fin b)) → Prop)
    (D : ∀ w, ι w → ℕ → ℝ) (v : ∀ w, ι w → ℕ) (η δ c α : ∀ w, ι w → ℝ) : Prop :=
  ∀ n (j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n),
    familyClassSum s (GrowingQuotientCanonicalFamily w₀ n U P j) / classBenchmark s n ≤
      classGrowingHotKernel s (n - j.1.1) j.1.1 (v j.1.1 j.2) (D j.1.1 j.2 (n - j.1.1))
          (η j.1.1 j.2) (δ j.1.1 j.2) (c j.1.1 j.2) +
        classWidthColdKernel s (n - j.1.1) j.1.1 (D j.1.1 j.2 (n - j.1.1)) (α j.1.1 j.2) *
          classMomentRatio s (n - j.1.1)

/-- The class form of `growingQuotientOrderLocalPhysicalBound_of_completeSource`. The
coefficient gains the factor `|U|^s`. -/
theorem classGrowingLocalPhysicalBound_of_completeSource (s w₀ : ℕ)
    (U : ∀ w, ι w → Subgroup (Equiv.Perm (Fin w)))
    (P : ∀ w (i : ι w) b, Subgroup (U w i × Equiv.Perm (Fin b)) → Prop)
    (R : ∀ w, ι w → Type*) [∀ w i, Group (R w i)] [∀ w i, Finite (R w i)]
    (D : ∀ w, ι w → ℕ → ℝ) (v : ∀ w, ι w → ℕ) (η δ c α : ∀ w, ι w → ℝ)
    (ρR : ∀ w i, R w i →* Equiv.Perm (Fin (v w i)))
    (hρR : ∀ w i, Function.Injective (ρR w i))
    (hP : ∀ w i b, FusionOrbitNatural (U w i) (P w i b))
    (hD : ∀ w i b, 0 ≤ D w i b)
    (hα : ∀ w i, α w i = η w i + c w i)
    (henvelope : ∀ w i b (J : Subgroup (Equiv.Perm (Fin b))),
      fusionCompleteSourceSum (U w i) (P w i b) J ≤
        (D w i b * (2 : ℝ) ^ (η w i * b)) * completeQuotientWeight (R := R w i) J) :
    ClassGrowingLocalPhysicalBound s w₀ U P
      (fun w i b => (Nat.card (U w i) : ℝ) ^ s * D w i b) v η δ c α := by
  intro n j
  obtain ⟨⟨w, hw⟩, i⟩ := j
  have hwn : w ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hw).2
  have hbound := fusionPhysical_growingQuotient_classKernel_bound
    (U w i) (P w i (n - w)) (hP w i (n - w)) s (ρR w i) (hρR w i) (D w i (n - w))
    (η w i) (δ w i) (c w i) (hD w i (n - w)) (henvelope w i (n - w))
  rw [Nat.sub_add_cancel hwn] at hbound
  rw [GrowingQuotientCanonicalFamily, familyClassSum_widthCanonical]
  refine hbound.trans_eq ?_
  dsimp only
  rw [hα w i]

/-- The class form of `growingQuotientOrderPhysicalBound_of_local`. -/
theorem classGrowingPhysicalBound_of_local (s : ℕ)
    (error : ℕ → ℝ) (w₀ : ℕ) (hw₀ : 1 ≤ w₀)
    (F : ∀ n, Set (Subgroup (Equiv.Perm (Fin n))))
    (U : ∀ w, ι w → Subgroup (Equiv.Perm (Fin w)))
    (P : ∀ w (i : ι w) b, Subgroup (U w i × Equiv.Perm (Fin b)) → Prop)
    (D : ∀ w, ι w → ℕ → ℝ) (v : ∀ w, ι w → ℕ) (η δ c α : ∀ w, ι w → ℝ)
    (herror : ∀ᶠ n : ℕ in atTop, error n ≤ familyClassSum s (F n) / classBenchmark s n)
    (hcover : ∀ n H, H ∈ F n →
      ∃ j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n,
        H ∈ GrowingQuotientCanonicalFamily w₀ n U P j)
    (hlocal : ClassGrowingLocalPhysicalBound s w₀ U P D v η δ c α) :
    ClassGrowingPhysicalBound s error w₀ D v η δ c α := by
  filter_upwards [herror] with n herrorn
  have hsum := familyClassSum_union_le s (F n)
    (fun j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n =>
      GrowingQuotientCanonicalFamily w₀ n U P j) (hcover n)
  apply herrorn.trans
  calc
    familyClassSum s (F n) / classBenchmark s n ≤
        (∑ j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n,
          familyClassSum s (GrowingQuotientCanonicalFamily w₀ n U P j)) /
            classBenchmark s n :=
      div_le_div_of_nonneg_right hsum (classBenchmark_pos s n).le
    _ = ∑ j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n,
        familyClassSum s (GrowingQuotientCanonicalFamily w₀ n U P j) /
          classBenchmark s n := Finset.sum_div _ _ _
    _ ≤ ∑ j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n,
        (classGrowingHotKernel s (n - j.1.1) j.1.1 (v j.1.1 j.2) (D j.1.1 j.2 (n - j.1.1))
            (η j.1.1 j.2) (δ j.1.1 j.2) (c j.1.1 j.2) +
          classWidthColdKernel s (n - j.1.1) j.1.1 (D j.1.1 j.2 (n - j.1.1)) (α j.1.1 j.2) *
            classMomentRatio s (n - j.1.1)) :=
      Finset.sum_le_sum (fun j _ => hlocal n j)
    _ = classGrowingHotTotal s w₀ n D v η δ c +
        ∑ b ∈ Finset.range n, classGrowingColdRow s w₀ D α n b * classMomentRatio s b := by
      rw [Finset.sum_add_distrib, Fintype.sum_sigma, Fintype.sum_sigma]
      rw [classGrowingColdRow_weighted_sum s w₀ hw₀ D α (classMomentRatio s) n]
      let hot : ℕ → ℝ := fun w => ∑ i,
        classGrowingHotKernel s (n - w) w (v w i) (D w i (n - w)) (η w i) (δ w i) (c w i)
      let cold : ℕ → ℝ := fun w =>
        (∑ i, classWidthColdKernel s (n - w) w (D w i (n - w)) (α w i)) *
          classMomentRatio s (n - w)
      have hhot := sum_Ico_subtype' (w₀ := w₀) (n := n) hot
      have hcold := sum_Ico_subtype' (w₀ := w₀) (n := n) cold
      simpa only [hot, cold, classGrowingHotTotal, classGrowingColdWidthSum, Finset.sum_mul] using
        congrArg₂ (· + ·) hhot hcold

end Menu

end SymmetricSubgroupAsymptotics

end
