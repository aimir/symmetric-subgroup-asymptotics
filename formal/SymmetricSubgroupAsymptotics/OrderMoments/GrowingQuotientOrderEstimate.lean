module

public import SymmetricSubgroupAsymptotics.OrderMoments.FusionOrderWidth
public import SymmetricSubgroupAsymptotics.OrderMoments.FusionOrderKernels
public import SymmetricSubgroupAsymptotics.OrderMoments.OrderForwardAlgebra
public import SymmetricSubgroupAsymptotics.GroupTheory.GrowingQuotientForwardEstimate
public import SymmetricSubgroupAsymptotics.GroupTheory.GrowingQuotientPhysicalAssembly

@[expose] public section

/-!
# Growing quotient menus weighted by order

The weighted form of the growing-quotient forward estimate. The hot part keeps the unweighted
normalization and applies it to the order moments, whose coarse estimate has the same exponent
(`fusionCoarseEstimate_orderMoment`). The cold part uses the weighted width kernels, whose
pointing ratio keeps the quadratic term of the unweighted one at the cost of the constant
`weightedPointingConstant s` (`weightedWidthPointingRatio_quadratic_le`).

The local physical bound carries the factor `|U|^s` of the removed orbit into the coefficient.
Because `|U| ≤ w^w`, this does not change the mass bound (`growingMenuMassBound_of_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

open OrderFrontierClosure

/-! ### The quadratic weighted pointing bound -/

/-- The constant lost by the weighted pointing ratio. -/
def weightedPointingConstant (s : ℕ) : ℝ := (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * 3 ^ s

theorem weightedPointingConstant_nonneg (s : ℕ) : 0 ≤ weightedPointingConstant s := by
  unfold weightedPointingConstant
  positivity

/-- The weighted form of `fusionWidthPointingRatio_quadratic_le`. -/
theorem weightedWidthPointingRatio_quadratic_le (s b w : ℕ) :
    weightedWidthPointingRatio s b w ≤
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
  have hcoefpos : 0 < (weightedParityCoefficient s (parity (b + w)) (k + t) : ℝ) := by
    exact_mod_cast weightedParityCoefficient_pos s (parity (b + w)) (k + t)
  have hcoef : (weightedParityCoefficient s (parity b) k : ℝ) /
      weightedParityCoefficient s (parity (b + w)) (k + t) ≤
      3 ^ s * ((k : ℝ) + 1) * (2 * ((k + t : ℕ) : ℝ)) ^ t := by
    apply (div_le_iff₀ hcoefpos).mpr
    exact_mod_cast weightedParityCoefficient_cross_shift s (parity b) (parity (b + w)) k t
  have hgauss : (weightedGaussianSum s k : ℝ) / weightedGaussianSum s (k + t) ≤
      eulerProduct⁻¹ ^ 2 * ((k : ℝ) + 1) *
        (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4 + (-(t : ℝ) * k / 2 - (t : ℝ) ^ 2 / 4 + 1 / 4)) := by
    apply (weightedGaussianRatio_le s k t).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (Nat.cast_nonneg (α := ℝ) t)]
  have hpoly : ((k : ℝ) + 1) ^ 2 * (2 * ((k + t : ℕ) : ℝ)) ^ t ≤
      ((b + w + 1 : ℕ) : ℝ) ^ (w + 2) := by
    have hk : (k : ℝ) + 1 ≤ ((b + w + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show k + 1 ≤ b + w + 1 by omega)
    have hn : 2 * ((k + t : ℕ) : ℝ) ≤ ((b + w + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * (k + t) ≤ b + w + 1 by omega)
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
  rw [weightedWidthPointingRatio_eq, ← hkt]
  change ((weightedGaussianSum s k : ℝ) / weightedGaussianSum s (k + t)) *
    ((weightedParityCoefficient s (parity b) k : ℝ) /
      weightedParityCoefficient s (parity (b + w)) (k + t)) ≤ _
  have hratio0 : (0 : ℝ) ≤ (weightedParityCoefficient s (parity b) k : ℝ) /
      weightedParityCoefficient s (parity (b + w)) (k + t) :=
    div_nonneg (by exact_mod_cast (weightedParityCoefficient_pos _ _ _).le) hcoefpos.le
  calc
    _ ≤ (eulerProduct⁻¹ ^ 2 * ((k : ℝ) + 1) *
          (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4 + (-(t : ℝ) * k / 2 - (t : ℝ) ^ 2 / 4 + 1 / 4))) *
        (3 ^ s * ((k : ℝ) + 1) * (2 * ((k + t : ℕ) : ℝ)) ^ t) :=
      mul_le_mul hgauss hcoef hratio0 (by positivity)
    _ = 3 ^ s * eulerProduct⁻¹ ^ 2 * (((k : ℝ) + 1) ^ 2 * (2 * ((k + t : ℕ) : ℝ)) ^ t) *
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

/-- The weighted form of `fusionWidthColdKernel_quadratic_le`. -/
theorem weightedWidthColdKernel_quadratic_le (s b w : ℕ) {D a α : ℝ}
    (hD : 0 ≤ D) (ha : 0 < a) :
    weightedWidthColdKernel s b w D a α ≤
      eulerProduct⁻¹ ^ 2 * ((b + w + 1 : ℕ) : ℝ) ^ (w + 2) *
        (weightedPointingConstant s * D / a) *
        (2 : ℝ) ^ (-(halfDegree w : ℝ) * b / 4 -
          (halfDegree w : ℝ) ^ 2 / 4 + (halfDegree w : ℝ) / 4 + 1 / 4 +
          α * b) := by
  unfold weightedWidthColdKernel
  have h := Real.rpow_add (by norm_num : (0 : ℝ) < 2) (-(halfDegree w : ℝ) * b / 4 -
    (halfDegree w : ℝ) ^ 2 / 4 + (halfDegree w : ℝ) / 4 + 1 / 4) (α * b)
  calc
    _ ≤ (weightedPointingConstant s *
          (eulerProduct⁻¹ ^ 2 * ((b + w + 1 : ℕ) : ℝ) ^ (w + 2) *
            (2 : ℝ) ^ (-(halfDegree w : ℝ) * b / 4 -
              (halfDegree w : ℝ) ^ 2 / 4 + (halfDegree w : ℝ) / 4 + 1 / 4))) *
        (D / a) * (2 : ℝ) ^ (α * b) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (weightedWidthPointingRatio_quadratic_le s b w)
          (div_nonneg hD ha.le)) (by positivity)
    _ = _ := by
      rw [h]
      ring

/-! ### Cold width sums and rows -/

/-- The weighted form of `growingQuotientColdWidthSum`. -/
def weightedGrowingColdWidthSum {ι : Type*} [Fintype ι]
    (s b w : ℕ) (D : ι → ℕ → ℝ) (A α : ι → ℝ) : ℝ :=
  ∑ i, weightedWidthColdKernel s b w (D i b) (A i) (α i)

theorem weightedGrowingColdWidthSum_nonneg {ι : Type*} [Fintype ι]
    (s b w : ℕ) (D : ι → ℕ → ℝ) (A α : ι → ℝ)
    (hD : ∀ i b, 0 ≤ D i b) (hA : ∀ i, 0 < A i) :
    0 ≤ weightedGrowingColdWidthSum s b w D A α := by
  unfold weightedGrowingColdWidthSum
  exact Finset.sum_nonneg fun i _ =>
    weightedWidthColdKernel_nonneg s b w (hD i b) (hA i)

/-- The weighted form of `growingQuotientColdWidthSum_le`. The overhead is taken for the
coefficients multiplied by `weightedPointingConstant s`. -/
theorem weightedGrowingColdWidthSum_le
    {ι : Type*} [Fintype ι]
    {ρ : ℝ} (s n w : ℕ) (D : ι → ℕ → ℝ) (A α : ι → ℝ)
    (hρ : 0 < ρ) (hρ8 : ρ ≤ 1 / 8)
    (hw : 3 ≤ w) (hwn : w ≤ n)
    (hD : ∀ i b, 0 ≤ D i b) (hA : ∀ i, 0 < A i)
    (hgap : ∀ i,
      α i ≤ (halfDegree w : ℝ) / 4 - ρ * w / 4)
    (hoverhead :
      eulerProduct⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (w + 2)) *
          (2 : ℝ) ^ ((halfDegree w : ℝ) / 4 + 1 / 4) *
          (∑ i, weightedPointingConstant s * D i (n - w) / A i) ≤
        (2 : ℝ) ^ (ρ * w * n / 16)) :
    weightedGrowingColdWidthSum s (n - w) w D A α ≤
      (2 : ℝ) ^ (-ρ * w * n / 8) := by
  let r := halfDegree w
  let b := n - w
  let K := weightedPointingConstant s
  have hK : 0 ≤ K := weightedPointingConstant_nonneg s
  have hbcast : (b : ℝ) = (n : ℝ) - w := by
    dsimp [b]
    rw [Nat.cast_sub hwn]
  have hentry (i : ι) :
      weightedWidthColdKernel s b w (D i b) (A i) (α i) ≤
        (eulerProduct⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (w + 2)) *
          (K * D i b / A i)) *
            (2 : ℝ) ^ (-ρ * w * b / 4 - (r : ℝ) ^ 2 / 4 +
              (r : ℝ) / 4 + 1 / 4) := by
    have hkernel := weightedWidthColdKernel_quadratic_le s b w
      (hD i b) (hA i) (α := α i)
    have hn : b + w = n := Nat.sub_add_cancel hwn
    have hexp :
        -(r : ℝ) * b / 4 - (r : ℝ) ^ 2 / 4 + (r : ℝ) / 4 + 1 / 4 +
            α i * b ≤
          -ρ * w * b / 4 - (r : ℝ) ^ 2 / 4 + (r : ℝ) / 4 + 1 / 4 := by
      have hgapb := mul_le_mul_of_nonneg_right (hgap i)
        (show (0 : ℝ) ≤ b by positivity)
      dsimp [r]
      nlinarith
    rw [hn] at hkernel
    exact hkernel.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
      (mul_nonneg
        (mul_nonneg (pow_nonneg (inv_nonneg.mpr euler_positive.le) 2)
          (by positivity)) (div_nonneg (mul_nonneg hK (hD i b)) (hA i).le)))
  have hsum : weightedGrowingColdWidthSum s b w D A α ≤
      (eulerProduct⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (w + 2)) *
        (∑ i, K * D i b / A i)) *
          (2 : ℝ) ^ (-ρ * w * b / 4 - (r : ℝ) ^ 2 / 4 +
            (r : ℝ) / 4 + 1 / 4) := by
    unfold weightedGrowingColdWidthSum
    calc
      _ ≤ ∑ i, (eulerProduct⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (w + 2)) *
          (K * D i b / A i)) *
            (2 : ℝ) ^ (-ρ * w * b / 4 - (r : ℝ) ^ 2 / 4 +
              (r : ℝ) / 4 + 1 / 4) :=
        Finset.sum_le_sum fun i _ => hentry i
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hsplit :
      (eulerProduct⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (w + 2)) *
        (∑ i, K * D i b / A i)) *
          (2 : ℝ) ^ (-ρ * w * b / 4 - (r : ℝ) ^ 2 / 4 +
            (r : ℝ) / 4 + 1 / 4) =
      (eulerProduct⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (w + 2)) *
        (2 : ℝ) ^ ((r : ℝ) / 4 + 1 / 4) *
          (∑ i, K * D i b / A i)) *
        (2 : ℝ) ^ (-ρ * w * b / 4 - (r : ℝ) ^ 2 / 4) := by
    rw [show -ρ * (w : ℝ) * b / 4 - (r : ℝ) ^ 2 / 4 + r / 4 + 1 / 4 =
      (r / 4 + 1 / 4) + (-ρ * w * b / 4 - r ^ 2 / 4) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    ring
  have hoverhead' :
      eulerProduct⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (w + 2)) *
          (2 : ℝ) ^ ((r : ℝ) / 4 + 1 / 4) *
          (∑ i, K * D i b / A i) ≤
        (2 : ℝ) ^ (ρ * w * n / 16) := by
    simpa only [r, b, K] using hoverhead
  have hmain : weightedGrowingColdWidthSum s b w D A α ≤
      (2 : ℝ) ^ (ρ * w * n / 16) *
        (2 : ℝ) ^ (-ρ * w * b / 4 - (r : ℝ) ^ 2 / 4) := by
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
    mul_nonneg (mul_nonneg hρ0 (by positivity))
      (sub_nonneg.mpr (by exact_mod_cast hwn))
  have hexp :
      ρ * w * n / 16 + (-ρ * w * b / 4 - (r : ℝ) ^ 2 / 4) ≤
        -ρ * w * n / 8 := by
    rw [hbcast]
    nlinarith
  calc
    _ ≤ (2 : ℝ) ^ (ρ * w * n / 16) *
        (2 : ℝ) ^ (-ρ * w * b / 4 - (r : ℝ) ^ 2 / 4) := hmain
    _ = (2 : ℝ) ^
        (ρ * w * n / 16 + (-ρ * w * b / 4 - (r : ℝ) ^ 2 / 4)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

section Menu

variable {ι : ℕ → Type*} [∀ w, Fintype (ι w)]

/-- The weighted form of `growingQuotientColdRow`. -/
def weightedGrowingColdRow (s w₀ : ℕ)
    (D : ∀ w, ι w → ℕ → ℝ) (A α : ∀ w, ι w → ℝ)
    (n b : ℕ) : ℝ :=
  ∑ w ∈ Finset.Ico w₀ (n + 1),
    if b + w = n then weightedGrowingColdWidthSum s b w (D w) (A w) (α w) else 0

theorem weightedGrowingColdRow_nonneg (s w₀ : ℕ)
    (D : ∀ w, ι w → ℕ → ℝ) (A α : ∀ w, ι w → ℝ)
    (hD : ∀ w i b, 0 ≤ D w i b) (hA : ∀ w i, 0 < A w i)
    (n b : ℕ) :
    0 ≤ weightedGrowingColdRow s w₀ D A α n b := by
  unfold weightedGrowingColdRow
  apply Finset.sum_nonneg
  intro w _
  split_ifs
  · exact weightedGrowingColdWidthSum_nonneg s b w (D w) (A w) (α w) (hD w) (hA w)
  · exact le_rfl

/-- The weighted form of `growingQuotientColdRow_weighted_sum`. -/
theorem weightedGrowingColdRow_weighted_sum (s w₀ : ℕ) (hw₀ : 1 ≤ w₀)
    (D : ∀ w, ι w → ℕ → ℝ) (A α : ∀ w, ι w → ℝ)
    (a : ℕ → ℝ) (n : ℕ) :
    (∑ b ∈ Finset.range n,
      weightedGrowingColdRow s w₀ D A α n b * a b) =
      ∑ w ∈ Finset.Ico w₀ (n + 1),
        weightedGrowingColdWidthSum s (n - w) w (D w) (A w) (α w) * a (n - w) := by
  unfold weightedGrowingColdRow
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

/-- The weighted form of `growingQuotientColdRow_sum_le`. -/
theorem weightedGrowingColdRow_sum_le
    {ρ : ℝ} (s w₀ n : ℕ)
    (D : ∀ w, ι w → ℕ → ℝ) (A α : ∀ w, ι w → ℝ)
    (hρ : 0 < ρ) (hρ8 : ρ ≤ 1 / 8) (hw₀ : 3 ≤ w₀)
    (hD : ∀ w i b, 0 ≤ D w i b) (hA : ∀ w i, 0 < A w i)
    (hgap : ∀ w i,
      α w i ≤ (halfDegree w : ℝ) / 4 - ρ * w / 4)
    (hoverhead : ∀ w, w ∈ Finset.Ico w₀ (n + 1) →
      eulerProduct⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (w + 2)) *
          (2 : ℝ) ^ ((halfDegree w : ℝ) / 4 + 1 / 4) *
          (∑ i, weightedPointingConstant s * D w i (n - w) / A w i) ≤
        (2 : ℝ) ^ (ρ * w * n / 16))
    (hratio : (2 : ℝ) ^ (-ρ * n / 8) ≤ 1 / 2) :
    (∑ b ∈ Finset.range n, weightedGrowingColdRow s w₀ D A α n b) ≤
      2 * (2 : ℝ) ^ (-ρ * w₀ * n / 8) := by
  have hsum := weightedGrowingColdRow_weighted_sum s w₀ (by omega) D A α (fun _ => 1) n
  simp only [mul_one] at hsum
  rw [hsum]
  let x : ℝ := (2 : ℝ) ^ (-ρ * n / 8)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x < 1 := hratio.trans_lt (by norm_num)
  have hwidth (w : ℕ) (hw : w ∈ Finset.Ico w₀ (n + 1)) :
      weightedGrowingColdWidthSum s (n - w) w (D w) (A w) (α w) ≤ x ^ w := by
    have hww := Finset.mem_Ico.mp hw
    have hwn : w ≤ n := by omega
    have hlocal := weightedGrowingColdWidthSum_le s n w (D w) (A w) (α w)
      hρ hρ8 (hw₀.trans hww.1) hwn (hD w) (hA w) (hgap w)
      (hoverhead w hw)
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
        rw [← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      rw [hp]
      ring

/-! ### Mass bounds with a width-power overhead -/

theorem eventually_natpow_le_two_rpow (p : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ p ≤ (2 : ℝ) ^ (γ * n) := by
  filter_upwards [eventually_exponential_le_inv_rpow hγ (p : ℝ), eventually_ge_atTop 1]
    with n hexp hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Real.rpow_natCast] at hexp
  have hpos : (0 : ℝ) < (n : ℝ) ^ p := by positivity
  have h2 : (2 : ℝ) ^ (γ * n) * (2 : ℝ) ^ (-γ * n) = 1 := by
    rw [← Real.rpow_add (by norm_num)]
    simp
  have hm := mul_le_mul_of_nonneg_left hexp
    (show (0 : ℝ) ≤ (2 : ℝ) ^ (γ * n) * (n : ℝ) ^ p by positivity)
  rw [show (2 : ℝ) ^ (γ * n) * (n : ℝ) ^ p * (2 : ℝ) ^ (-γ * n) =
      (n : ℝ) ^ p * ((2 : ℝ) ^ (γ * n) * (2 : ℝ) ^ (-γ * n)) by ring, h2,
    mul_one, mul_one_div, mul_div_assoc, div_self hpos.ne', mul_one] at hm
  exact hm

theorem eventually_const_le_two_rpow' {K γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, K ≤ (2 : ℝ) ^ (γ * n) := by
  filter_upwards [eventually_natpow_le_two_rpow 1 hγ, eventually_ge_atTop ⌈K⌉₊]
    with n hpow hn
  have hK : K ≤ n := (Nat.le_ceil K).trans (by exact_mod_cast hn)
  rw [pow_one] at hpow
  exact hK.trans hpow

/-- Coefficients bounded by a constant times `w^{wp}` times those of a menu with a mass
bound have a mass bound. -/
theorem growingMenuMassBound_of_le (w₀ : ℕ) (hw₀ : 1 ≤ w₀)
    (D D' : ∀ w, ι w → ℕ → ℝ) (A : ∀ w, ι w → ℝ) (K : ℝ) (p : ℕ) (hK : 0 ≤ K)
    (hD : ∀ w i b, 0 ≤ D w i b) (hA : ∀ w i, 0 < A w i)
    (hD' : ∀ w i b, D' w i b ≤ K * (w : ℝ) ^ (w * p) * D w i b)
    (hmass : GrowingMenuMassBound w₀ D A) :
    GrowingMenuMassBound w₀ D' A := by
  intro γ hγ
  have hγ3 : 0 < γ / 3 := by positivity
  filter_upwards [hmass (γ / 3) hγ3, eventually_const_le_two_rpow' (K := K) hγ3,
    eventually_natpow_le_two_rpow p hγ3] with n hn hKn hpn
  intro w hw
  have hww := Finset.mem_Ico.mp hw
  have hwn : w ≤ n := by omega
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
  have hsum : (∑ i, D' w i (n - w) / A w i) ≤
      K * (w : ℝ) ^ (w * p) * ∑ i, D w i (n - w) / A w i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hD' w i (n - w)) (hA w i).le
  have hpow : (w : ℝ) ^ (w * p) ≤ (2 : ℝ) ^ (γ / 3 * w * n) := by
    calc
      (w : ℝ) ^ (w * p) ≤ (n : ℝ) ^ (w * p) :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hwn) _
      _ = ((n : ℝ) ^ p) ^ w := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ ((2 : ℝ) ^ (γ / 3 * n)) ^ w := pow_le_pow_left₀ (by positivity) hpn w
      _ = (2 : ℝ) ^ (γ / 3 * w * n) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
  have hn0 : (0 : ℝ) ≤ n := by positivity
  calc
    _ ≤ K * (w : ℝ) ^ (w * p) * ∑ i, D w i (n - w) / A w i := hsum
    _ ≤ (2 : ℝ) ^ (γ / 3 * n) * (2 : ℝ) ^ (γ / 3 * w * n) *
        (2 : ℝ) ^ (γ / 3 * w * n) := by
      apply mul_le_mul (mul_le_mul hKn hpow (by positivity) (by positivity)) (hn _ hw)
        (Finset.sum_nonneg fun i _ => div_nonneg (hD w i _) (hA w i).le) (by positivity)
    _ = (2 : ℝ) ^ (γ / 3 * n + γ / 3 * w * n + γ / 3 * w * n) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (2 : ℝ) ^ (γ * w * n) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith [mul_nonneg hγ3.le (mul_nonneg (sub_nonneg.mpr hw1) hn0)]

/-! ### The forward estimate -/

/-- The weighted form of `GrowingQuotientPhysicalBound`. -/
def GrowingQuotientOrderPhysicalBound (s : ℕ) (error : ℕ → ℝ) (w₀ : ℕ)
    (D : ∀ w, ι w → ℕ → ℝ) (A : ∀ w, ι w → ℝ)
    (v : ∀ w, ι w → ℕ) (η δ c α : ∀ w, ι w → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop,
    error n ≤
      growingQuotientHotTotal (orderMoment s) w₀ n D A v η δ c +
      ∑ b ∈ Finset.range n,
        weightedGrowingColdRow s w₀ D A α n b * orderMomentRatio s b

/-- The weighted form of `growingQuotient_exponentialForwardEstimate`. -/
noncomputable def growingQuotient_orderForwardEstimate (s : ℕ)
    (error : ℕ → ℝ) {ρ : ℝ} (w₀ : ℕ)
    (D : ∀ w, ι w → ℕ → ℝ) (A : ∀ w, ι w → ℝ)
    (v : ∀ w, ι w → ℕ) (η δ c α : ∀ w, ι w → ℝ)
    (hρ : 0 < ρ) (hρ8 : ρ ≤ 1 / 8) (hw₀ : 3 ≤ w₀)
    (hD : ∀ w i b, 0 ≤ D w i b) (hA : ∀ w i, 0 < A w i)
    (hp : GrowingQuotientParameterBound ρ v η δ c α)
    (hmass : GrowingMenuMassBound w₀ D A)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (hphysical : GrowingQuotientOrderPhysicalBound s error w₀ D A v η δ c α) :
    OrderForwardEstimate s error := by
  let L : ℝ := 1 + 1 / (2 * ρ)
  let ε : ℝ := ρ ^ 2 / (16 * L ^ 2)
  have hL : 0 < L := by dsimp [L]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεbound : ε * L ^ 2 ≤ ρ ^ 2 / 16 := by
    dsimp [ε]
    field_simp [ne_of_gt hL]
    norm_num
  have hDK : ∀ w i b, 0 ≤ weightedPointingConstant s * D w i b :=
    fun w i b => mul_nonneg (weightedPointingConstant_nonneg s) (hD w i b)
  have hmassK : GrowingMenuMassBound w₀ (fun w i b => weightedPointingConstant s * D w i b) A :=
    growingMenuMassBound_of_le w₀ (by omega) D _ A (weightedPointingConstant s) 0
      (weightedPointingConstant_nonneg s) hD hA (fun w i b => by simp) hmass
  have hgraph := eventually_growing_graph_coarse
    (orderMoment s) (fusionCoarseEstimate_orderMoment s hcoarse) w₀ v δ hρ
      (hρ8.trans (by norm_num)) hp.degree_lower hε
  have hcold := growingMenuMass_cold_overhead w₀ _ A hρ hw₀ hDK hA hmassK
  have hhot := growingMenuMass_hot_overhead w₀ D A hρ hD hA hmass
  have hratio := eventually_growing_ratio_half hρ
  have hall : ∀ᶠ n : ℕ in atTop,
      error n ≤
        growingQuotientHotTotal (orderMoment s) w₀ n D A v η δ c +
        ∑ b ∈ Finset.range n,
          weightedGrowingColdRow s w₀ D A α n b * orderMomentRatio s b ∧
      (∀ w, w ∈ Finset.Ico w₀ (n + 1) →
        eulerProduct⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (w + 2)) *
            (2 : ℝ) ^ ((halfDegree w : ℝ) / 4 + 1 / 4) *
            (∑ i, weightedPointingConstant s * D w i (n - w) / A w i) ≤
          (2 : ℝ) ^ (ρ * w * n / 16)) ∧
      eulerProduct⁻¹ * (((n + 1 : ℕ) : ℝ) ^ n) *
          (2 : ℝ) ^ (5 * (n : ℝ) / 8 + 1 / 4) *
          (∑ w ∈ Finset.Ico w₀ (n + 1), ∑ i, D w i (n - w) / A w i) ≤
        (2 : ℝ) ^ (ρ ^ 2 * (n : ℝ) ^ 2 / 16) ∧
      (∀ w, w ∈ Finset.Ico w₀ (n + 1) → ∀ i,
        orderMoment s (growingQuotientGraphDegree (δ w i) (n - w) (v w i)) ≤
          (2 : ℝ) ^ ((1 / 16 + ε) *
            (growingQuotientGraphDegree (δ w i) (n - w) (v w i) : ℝ) ^ 2)) ∧
      (2 : ℝ) ^ (-ρ * n / 8) ≤ 1 / 2 := by
    filter_upwards [hphysical, hcold, hhot, hgraph, hratio] with
      n hphysicaln hcoldn hhotn hgraphn hration
    exact ⟨hphysicaln, hcoldn, hhotn, hgraphn, hration⟩
  let witness := eventually_atTop.mp hall
  let N : ℕ := Classical.choose witness
  have hN := Classical.choose_spec witness
  let N₀ := max 1 N
  let rate : ℝ := ρ ^ 2 / 8
  refine
    { scalar := fun n => growingQuotientHotTotal (orderMoment s) w₀ n D A v η δ c
      kernel := weightedGrowingColdRow s w₀ D A α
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
    exact weightedGrowingColdRow_nonneg s w₀ D A α hD hA n b
  · intro n hn
    exact (hN n ((le_max_right 1 N).trans hn)).1
  · intro n hn
    have hn1 : 1 ≤ n := (le_max_left 1 N).trans hn
    obtain ⟨_, _, hhotn, hgraphn, _⟩ :=
      hN n ((le_max_right 1 N).trans hn)
    have hscalar := growingQuotientHotTotal_le
      (orderMoment s) w₀ n D A v η δ c
      hρ hρ8 (show 0 ≤ ε by exact hε.le) hD hA hp.delta_nonneg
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
          (mul_nonneg (show 0 ≤ (n : ℝ) by positivity)
            (sub_nonneg.mpr hnR))]
  · intro n hn
    obtain ⟨_, hcoldn, _, _, hration⟩ :=
      hN n ((le_max_right 1 N).trans hn)
    have hrow := weightedGrowingColdRow_sum_le s w₀ n D A α hρ hρ8 hw₀
      hD hA hp.cold_gap hcoldn hration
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

/-! ### Local physical bounds -/

theorem growingQuotientHotKernel_mul_left (f : ℕ → ℝ) (b w v : ℕ) (k D A η δ c : ℝ) :
    growingQuotientHotKernel f b w v (k * D) A η δ c =
      k * growingQuotientHotKernel f b w v D A η δ c := by
  unfold growingQuotientHotKernel
  ring

/-- The weighted form of `GrowingQuotientLocalPhysicalBound`. -/
def GrowingQuotientOrderLocalPhysicalBound (s w₀ : ℕ)
    (U : ∀ w, ι w → Subgroup (Equiv.Perm (Fin w)))
    (P : ∀ w (i : ι w) b,
      Subgroup (U w i × Equiv.Perm (Fin b)) → Prop)
    (D : ∀ w, ι w → ℕ → ℝ) (A : ∀ w, ι w → ℝ)
    (v : ∀ w, ι w → ℕ) (η δ c α : ∀ w, ι w → ℝ) : Prop :=
  ∀ n (j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n),
    familyOrderSum s (GrowingQuotientCanonicalFamily w₀ n U P j) / weightedBenchmark s n ≤
      growingQuotientHotKernel (orderMoment s)
          (n - j.1.1) j.1.1 (v j.1.1 j.2)
          (D j.1.1 j.2 (n - j.1.1)) (A j.1.1 j.2)
          (η j.1.1 j.2) (δ j.1.1 j.2) (c j.1.1 j.2) +
        weightedWidthColdKernel s (n - j.1.1) j.1.1
          (D j.1.1 j.2 (n - j.1.1)) (A j.1.1 j.2)
          (α j.1.1 j.2) * orderMomentRatio s (n - j.1.1)

/-- The weighted form of `growingQuotientLocalPhysicalBound_of_completeSource`. The coefficient
gains the factor `|U|^s`. -/
theorem growingQuotientOrderLocalPhysicalBound_of_completeSource (s w₀ : ℕ)
    (U : ∀ w, ι w → Subgroup (Equiv.Perm (Fin w)))
    (P : ∀ w (i : ι w) b,
      Subgroup (U w i × Equiv.Perm (Fin b)) → Prop)
    (R : ∀ w, ι w → Type*)
    [∀ w i, Group (R w i)] [∀ w i, Finite (R w i)]
    (D : ∀ w, ι w → ℕ → ℝ) (A : ∀ w, ι w → ℝ)
    (v : ∀ w, ι w → ℕ) (η δ c α : ∀ w, ι w → ℝ)
    (ρR : ∀ w i, R w i →* Equiv.Perm (Fin (v w i)))
    (hρR : ∀ w i, Function.Injective (ρR w i))
    (hP : ∀ w i b, FusionOrbitNatural (U w i) (P w i b))
    (hD : ∀ w i b, 0 ≤ D w i b)
    (hA : ∀ w i, A w i =
      (Nat.card (Subgroup.normalizer
        (U w i : Set (Equiv.Perm (Fin w)))) : ℝ))
    (hα : ∀ w i, α w i = η w i + c w i)
    (henvelope : ∀ w i b (J : Subgroup (Equiv.Perm (Fin b))),
      fusionCompleteSourceSum (U w i) (P w i b) J ≤
        (D w i b * (2 : ℝ) ^ (η w i * b)) *
          completeQuotientWeight (R := R w i) J) :
    GrowingQuotientOrderLocalPhysicalBound s w₀ U P
      (fun w i b => (Nat.card (U w i) : ℝ) ^ s * D w i b) A v η δ c α := by
  intro n j
  obtain ⟨⟨w, hw⟩, i⟩ := j
  have hwn : w ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hw).2
  have hbound := fusionPhysical_growingQuotient_orderKernel_bound
    (U w i) (P w i (n - w)) (hP w i (n - w)) s
    (ρR w i) (hρR w i) (D w i (n - w))
      (η w i) (δ w i) (c w i) (hD w i (n - w))
      (henvelope w i (n - w))
  rw [Nat.sub_add_cancel hwn] at hbound
  rw [GrowingQuotientCanonicalFamily, familyOrderSum_widthCanonical]
  refine hbound.trans_eq ?_
  dsimp only
  rw [growingQuotientHotKernel_mul_left, weightedWidthColdKernel_mul_left, hA w i, hα w i]
  ring

theorem sum_Ico_subtype' {w₀ n : ℕ} (f : ℕ → ℝ) :
    (∑ w : {w : ℕ // w ∈ Finset.Ico w₀ (n + 1)}, f w.1) =
      ∑ w ∈ Finset.Ico w₀ (n + 1), f w :=
  (Finset.sum_subtype (Finset.Ico w₀ (n + 1)) (fun _ => Iff.rfl) f).symm

/-- The weighted form of `growingQuotientPhysicalBound_of_local`. -/
theorem growingQuotientOrderPhysicalBound_of_local (s : ℕ)
    (error : ℕ → ℝ) (w₀ : ℕ) (hw₀ : 1 ≤ w₀)
    (F : ∀ n, Set (Subgroup (Equiv.Perm (Fin n))))
    (U : ∀ w, ι w → Subgroup (Equiv.Perm (Fin w)))
    (P : ∀ w (i : ι w) b,
      Subgroup (U w i × Equiv.Perm (Fin b)) → Prop)
    (D : ∀ w, ι w → ℕ → ℝ) (A : ∀ w, ι w → ℝ)
    (v : ∀ w, ι w → ℕ) (η δ c α : ∀ w, ι w → ℝ)
    (herror : ∀ᶠ n : ℕ in atTop,
      error n ≤ familyOrderSum s (F n) / weightedBenchmark s n)
    (hcover : ∀ n H, H ∈ F n →
      ∃ j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n,
        H ∈ GrowingQuotientCanonicalFamily w₀ n U P j)
    (hlocal : GrowingQuotientOrderLocalPhysicalBound s w₀ U P D A v η δ c α) :
    GrowingQuotientOrderPhysicalBound s error w₀ D A v η δ c α := by
  filter_upwards [herror] with n herrorn
  have hsum := familyOrderSum_union_le s (F n)
    (fun j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n =>
      GrowingQuotientCanonicalFamily w₀ n U P j) (hcover n)
  apply herrorn.trans
  calc
    familyOrderSum s (F n) / weightedBenchmark s n ≤
        (∑ j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n,
          familyOrderSum s (GrowingQuotientCanonicalFamily w₀ n U P j)) /
            weightedBenchmark s n :=
      div_le_div_of_nonneg_right hsum (weightedBenchmark_pos s n).le
    _ = ∑ j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n,
        familyOrderSum s (GrowingQuotientCanonicalFamily w₀ n U P j) /
          weightedBenchmark s n := Finset.sum_div _ _ _
    _ ≤ ∑ j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n,
        (growingQuotientHotKernel (orderMoment s)
            (n - j.1.1) j.1.1 (v j.1.1 j.2)
            (D j.1.1 j.2 (n - j.1.1)) (A j.1.1 j.2)
            (η j.1.1 j.2) (δ j.1.1 j.2) (c j.1.1 j.2) +
          weightedWidthColdKernel s (n - j.1.1) j.1.1
            (D j.1.1 j.2 (n - j.1.1)) (A j.1.1 j.2)
            (α j.1.1 j.2) * orderMomentRatio s (n - j.1.1)) :=
      Finset.sum_le_sum (fun j _ => hlocal n j)
    _ = growingQuotientHotTotal (orderMoment s) w₀ n D A v η δ c +
        ∑ b ∈ Finset.range n,
          weightedGrowingColdRow s w₀ D A α n b * orderMomentRatio s b := by
      rw [Finset.sum_add_distrib, Fintype.sum_sigma, Fintype.sum_sigma]
      rw [weightedGrowingColdRow_weighted_sum s w₀ hw₀ D A α (orderMomentRatio s) n]
      let hot : ℕ → ℝ := fun w => ∑ i,
        growingQuotientHotKernel (orderMoment s)
          (n - w) w (v w i) (D w i (n - w)) (A w i)
          (η w i) (δ w i) (c w i)
      let cold : ℕ → ℝ := fun w => (∑ i,
        weightedWidthColdKernel s (n - w) w (D w i (n - w))
          (A w i) (α w i)) * orderMomentRatio s (n - w)
      have hhot := sum_Ico_subtype' (w₀ := w₀) (n := n) hot
      have hcold := sum_Ico_subtype' (w₀ := w₀) (n := n) cold
      simpa only [hot, cold, growingQuotientHotTotal,
        weightedGrowingColdWidthSum, Finset.sum_mul] using
          congrArg₂ (· + ·) hhot hcold

end Menu

end SymmetricSubgroupAsymptotics.OrderMoments
