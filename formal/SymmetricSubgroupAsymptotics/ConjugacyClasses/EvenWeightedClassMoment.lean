module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.WeightedCriticalClasses
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.OddClassOrderTransfer

@[expose] public section

/-!
# The class moments of the even critical subgroups

Let `s` be fixed. The class sum of the critical subgroups `H` of `S_{2R}` with weight `|H|^s` is
`G_R(s) c̃_R(s) (1 + O(2^{-R/64}))` (`evenCriticalClassMoment_relative_error`), where `G_R(s)` is the
weighted Gaussian sum and `c̃_R(s)` is the coefficient of `x^R` in
`exp(x + (1/6 + 2^s) x² + 2^s x⁴/12)`.

The class sum splits over the critical profiles `p` of rank `R`. For each profile, the weighted
class sum is `w(p) 2^{st} G_R(s)` up to a relative error `ε_s(R) + V 2^{-(c2/2 + v4 + e8)}`
(`criticalProfileOrderClasses_sub_le`), where `w(p)` is the class weight and `t` the kernel rank.
For large `R`, `ε_s(R) = O(2^{-R/64})` (`weightedProfileError_le`). The weights sum to
`∑_p w(p) 2^{st} = c̃_R(s)` (`sum_classWeight_mul_two_pow`), and the factor
`2^{-(c2/2 + v4 + e8)}` costs `O(2^{-3R/16})` in the sum (`sum_classWeight_perturbed_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical
open Filter

namespace SymmetricSubgroupAsymptotics

attribute [local instance] Fintype.ofFinite

local instance evenWeightedClassMomentPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

open Module MulAction OrderMoments

/-! ### The conditions for large rank -/

/-- `y^4 = t' 2^{R/32}`. -/
theorem weightedLargeBase_pow_four (s R : ℕ) :
    weightedLargeBase s R ^ 4 = weightedRigidityBase s R * (2 : ℝ) ^ ((R : ℝ) / 32) := by
  have ht0 := (weightedRigidityBase_pos s R).le
  unfold weightedLargeBase
  rw [mul_pow, ← Real.rpow_natCast (weightedRigidityBase s R ^ ((1 : ℝ) / 4)),
    ← Real.rpow_mul ht0, ← Real.rpow_natCast ((2 : ℝ) ^ ((R : ℝ) / 128)),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have e1 : (1 : ℝ) / 4 * ((4 : ℕ) : ℝ) = 1 := by norm_num
  have e2 : (R : ℝ) / 128 * ((4 : ℕ) : ℝ) = R / 32 := by push_cast; ring
  rw [e1, e2, Real.rpow_one]

/-- For large `R`, `2^{32 s} B^{33} (24 R)^8 ≤ 2^{R/32}`, where `B` is the rigidity base of rank
`R + s`. -/
theorem eventually_weightedRigidity_pow_le (s : ℕ) :
    ∀ᶠ R : ℕ in atTop, (2 : ℝ) ^ (32 * s) * rigidityBase (R + s) ^ 33 * ((24 : ℝ) * R) ^ 8 ≤
      (2 : ℝ) ^ ((R : ℝ) / 32) := by
  have hφ := euler_positive
  have hφi : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr hφ.le
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hβ0 : 0 ≤ 8 * (1 + eulerProduct⁻¹) := by linarith
  have hβ : 0 ≤ 8 * (1 + eulerProduct⁻¹) * ((s : ℝ) + 1) := mul_nonneg hβ0 (by linarith)
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (32 * s) := pow_nonneg (by norm_num) _
  filter_upwards [eventually_mul_succ_pow_le_two_rpow
    (mul_nonneg (mul_nonneg h2 (pow_nonneg hβ 33)) (by norm_num : (0 : ℝ) ≤ 24 ^ 8)) 41
    (by norm_num : (0 : ℝ) < 1 / 32)] with R hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hB0 : 0 ≤ rigidityBase (R + s) := le_trans zero_le_one (one_le_rigidityBase _)
  have hB : rigidityBase (R + s) ≤ 8 * (1 + eulerProduct⁻¹) * ((s : ℝ) + 1) * ((R : ℝ) + 1) := by
    calc
      rigidityBase (R + s) = 8 * (1 + eulerProduct⁻¹) * (((R + s : ℕ) : ℝ) + 1) := rfl
      _ ≤ 8 * (1 + eulerProduct⁻¹) * (((s : ℝ) + 1) * ((R : ℝ) + 1)) := by
        have h : ((R + s : ℕ) : ℝ) + 1 ≤ ((s : ℝ) + 1) * ((R : ℝ) + 1) := by
          push_cast
          nlinarith only [mul_nonneg hs0 hR0]
        exact mul_le_mul_of_nonneg_left h hβ0
      _ = _ := by ring
  have hX0 : (0 : ℝ) ≤ (24 : ℝ) * R := mul_nonneg (by norm_num) hR0
  have hX1 : (24 : ℝ) * R ≤ 24 * ((R : ℝ) + 1) := by linarith only [hR0]
  have hR1 : (0 : ℝ) ≤ (R : ℝ) + 1 := by linarith only [hR0]
  calc
    _ ≤ (2 : ℝ) ^ (32 * s) * (8 * (1 + eulerProduct⁻¹) * ((s : ℝ) + 1) * ((R : ℝ) + 1)) ^ 33 *
        (24 * ((R : ℝ) + 1)) ^ 8 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 hB 33) h2)
        (pow_le_pow_left₀ hX0 hX1 8) (pow_nonneg hX0 8)
        (mul_nonneg h2 (pow_nonneg (mul_nonneg hβ hR1) 33))
    _ = ((2 : ℝ) ^ (32 * s) * (8 * (1 + eulerProduct⁻¹) * ((s : ℝ) + 1)) ^ 33 * 24 ^ 8) *
        ((R : ℝ) + 1) ^ 41 := by
      generalize (R : ℝ) + 1 = x
      generalize 8 * (1 + eulerProduct⁻¹) * ((s : ℝ) + 1) = b
      ring
    _ ≤ (2 : ℝ) ^ (1 / 32 * (R : ℝ)) := hR
    _ = _ := by rw [show (1 : ℝ) / 32 * R = R / 32 by ring]

section Conditions

variable {s R : ℕ}

/-- The parts of the polynomial bound. -/
theorem weighted_pow_mul_le (hR : 1 ≤ R)
    (hP : (2 : ℝ) ^ (32 * s) * rigidityBase (R + s) ^ 33 * ((24 : ℝ) * R) ^ 8 ≤
      (2 : ℝ) ^ ((R : ℝ) / 32))
    {e i j : ℕ} (he : e ≤ 32 * s) (hi : i ≤ 33) (hj : j ≤ 8) :
    (2 : ℝ) ^ e * rigidityBase (R + s) ^ i * ((24 : ℝ) * R) ^ j ≤ (2 : ℝ) ^ ((R : ℝ) / 32) := by
  have hB := one_le_rigidityBase (R + s)
  have hX : (1 : ℝ) ≤ 24 * R := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have h2 : (1 : ℝ) ≤ 2 := by norm_num
  calc
    _ ≤ (2 : ℝ) ^ (32 * s) * rigidityBase (R + s) ^ 33 * ((24 : ℝ) * R) ^ 8 :=
      mul_le_mul (mul_le_mul (pow_le_pow_right₀ h2 he) (pow_le_pow_right₀ hB hi)
          (pow_nonneg (by linarith) _) (pow_nonneg (by norm_num) _))
        (pow_le_pow_right₀ hX hj) (pow_nonneg (by linarith) _)
        (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by linarith) _))
    _ ≤ _ := hP

theorem natCast_add_eq (R s : ℕ) : ((R + s : ℕ) : ℝ) = (R : ℝ) + s := by push_cast; ring

/-- `t' ≤ 1`. -/
theorem weightedRigidityBase_le_one (hR : 1 ≤ R)
    (hP : (2 : ℝ) ^ (32 * s) * rigidityBase (R + s) ^ 33 * ((24 : ℝ) * R) ^ 8 ≤
      (2 : ℝ) ^ ((R : ℝ) / 32)) :
    weightedRigidityBase s R ≤ 1 := by
  have h := weighted_pow_mul_le hR hP (e := s) (i := 1) (j := 0) (by omega) (by norm_num)
    (by norm_num)
  rw [pow_one, pow_zero, mul_one] at h
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  unfold weightedRigidityBase
  calc
    _ ≤ (2 : ℝ) ^ ((R : ℝ) / 32) * (2 : ℝ) ^ (-((R + s : ℕ) : ℝ) / 16) :=
      mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by norm_num) _)
    _ ≤ (2 : ℝ) ^ (0 : ℝ) := two_rpow_mul_le (by rw [natCast_add_eq]; linarith)
    _ = 1 := Real.rpow_zero 2

/-- The condition `12 R t'^{1/4} ≤ 1/2` of the canonical bound. -/
theorem weighted_canonical_small (hR : 1 ≤ R)
    (hP : (2 : ℝ) ^ (32 * s) * rigidityBase (R + s) ^ 33 * ((24 : ℝ) * R) ^ 8 ≤
      (2 : ℝ) ^ ((R : ℝ) / 32)) :
    (R : ℝ) * 12 * weightedRigidityBase s R ^ ((1 : ℝ) / 4) ≤ 1 / 2 := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have h := weighted_pow_mul_le hR hP (e := s) (i := 1) (j := 4) (by omega) (by norm_num)
    (by norm_num)
  rw [pow_one] at h
  apply rank_mul_le_half hR
  apply rpow_quarter_le (weightedRigidityBase_pos s R).le (by positivity)
  unfold weightedRigidityBase
  calc
    (2 : ℝ) ^ s * rigidityBase (R + s) * (2 : ℝ) ^ (-((R + s : ℕ) : ℝ) / 16) *
          (24 * (R : ℝ)) ^ 4 =
        (2 : ℝ) ^ s * rigidityBase (R + s) * (24 * (R : ℝ)) ^ 4 *
          (2 : ℝ) ^ (-((R + s : ℕ) : ℝ) / 16) := by ring
    _ ≤ (2 : ℝ) ^ ((R : ℝ) / 32) * (2 : ℝ) ^ (-((R + s : ℕ) : ℝ) / 16) :=
      mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by norm_num) _)
    _ ≤ (2 : ℝ) ^ (0 : ℝ) := two_rpow_mul_le (by rw [natCast_add_eq]; linarith)
    _ = 1 := Real.rpow_zero 2

/-- `y (24 R)^2 ≤ 1`. -/
theorem weightedLargeBase_mul_sq_le_one (hR : 1 ≤ R)
    (hP : (2 : ℝ) ^ (32 * s) * rigidityBase (R + s) ^ 33 * ((24 : ℝ) * R) ^ 8 ≤
      (2 : ℝ) ^ ((R : ℝ) / 32)) :
    weightedLargeBase s R * (24 * (R : ℝ)) ^ 2 ≤ 1 := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hy0 := weightedLargeBase_nonneg s R
  have h := weighted_pow_mul_le hR hP (e := s) (i := 1) (j := 8) (by omega) (by norm_num) le_rfl
  rw [pow_one] at h
  have h4 : (weightedLargeBase s R * (24 * (R : ℝ)) ^ 2) ^ 4 ≤ 1 := by
    calc
      (weightedLargeBase s R * (24 * (R : ℝ)) ^ 2) ^ 4 =
          (2 : ℝ) ^ s * rigidityBase (R + s) * (24 * (R : ℝ)) ^ 8 *
            ((2 : ℝ) ^ (-((R + s : ℕ) : ℝ) / 16) * (2 : ℝ) ^ ((R : ℝ) / 32)) := by
        rw [mul_pow (weightedLargeBase s R), weightedLargeBase_pow_four]
        unfold weightedRigidityBase
        ring
      _ ≤ (2 : ℝ) ^ ((R : ℝ) / 32) *
            ((2 : ℝ) ^ (-((R + s : ℕ) : ℝ) / 16) * (2 : ℝ) ^ ((R : ℝ) / 32)) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = (2 : ℝ) ^ ((R : ℝ) / 32) * (2 : ℝ) ^ (-((R + s : ℕ) : ℝ) / 16) *
            (2 : ℝ) ^ ((R : ℝ) / 32) := by ring
      _ ≤ (2 : ℝ) ^ (-(R : ℝ) / 32) * (2 : ℝ) ^ ((R : ℝ) / 32) :=
        mul_le_mul_of_nonneg_right (two_rpow_mul_le (by rw [natCast_add_eq]; linarith))
          (by positivity)
      _ ≤ (2 : ℝ) ^ (0 : ℝ) := two_rpow_mul_le (by linarith)
      _ = 1 := Real.rpow_zero 2
  exact (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).mp h4

/-- `y ≤ 1`. -/
theorem weightedLargeBase_le_one (hR : 1 ≤ R)
    (hP : (2 : ℝ) ^ (32 * s) * rigidityBase (R + s) ^ 33 * ((24 : ℝ) * R) ^ 8 ≤
      (2 : ℝ) ^ ((R : ℝ) / 32)) :
    weightedLargeBase s R ≤ 1 := by
  have h := weightedLargeBase_mul_sq_le_one hR hP
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hX : (1 : ℝ) ≤ (24 * (R : ℝ)) ^ 2 := one_le_pow₀ (by linarith)
  have hy0 := weightedLargeBase_nonneg s R
  calc
    weightedLargeBase s R = weightedLargeBase s R * 1 := (mul_one _).symm
    _ ≤ weightedLargeBase s R * (24 * (R : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hX hy0
    _ ≤ 1 := h

/-- The condition `12 R y^{1/2} ≤ 1/2` of the noncanonical bound. -/
theorem weighted_noncanonical_small (hR : 1 ≤ R)
    (hP : (2 : ℝ) ^ (32 * s) * rigidityBase (R + s) ^ 33 * ((24 : ℝ) * R) ^ 8 ≤
      (2 : ℝ) ^ ((R : ℝ) / 32)) :
    (R : ℝ) * 12 * Real.sqrt (weightedLargeBase s R) ≤ 1 / 2 := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have h1 := weightedLargeBase_mul_sq_le_one hR hP
  have hs : weightedLargeBase s R ≤ (1 / (24 * (R : ℝ))) ^ 2 := by
    rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
    exact h1
  apply rank_mul_le_half hR
  calc
    Real.sqrt (weightedLargeBase s R) ≤ Real.sqrt ((1 / (24 * (R : ℝ))) ^ 2) :=
      Real.sqrt_le_sqrt hs
    _ = 1 / (24 * (R : ℝ)) := Real.sqrt_sq (by positivity)

/-- `B t'^{1/2} ≤ 2^{-R/64}`. -/
theorem weighted_rigidity_error_le (hR : 1 ≤ R)
    (hP : (2 : ℝ) ^ (32 * s) * rigidityBase (R + s) ^ 33 * ((24 : ℝ) * R) ^ 8 ≤
      (2 : ℝ) ^ ((R : ℝ) / 32)) :
    rigidityBase (R + s) * weightedRigidityBase s R ^ ((1 : ℝ) / 2) ≤
      (2 : ℝ) ^ (-(R : ℝ) / 64) := by
  have hB := one_le_rigidityBase (R + s)
  have ht0 := (weightedRigidityBase_pos s R).le
  have h := weighted_pow_mul_le hR hP (e := s) (i := 3) (j := 0) (by omega) (by norm_num)
    (by norm_num)
  rw [pow_zero, mul_one] at h
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have h2 : (weightedRigidityBase s R ^ ((1 : ℝ) / 2)) ^ 2 = weightedRigidityBase s R := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]
    norm_num
  have h64 : ((2 : ℝ) ^ (-(R : ℝ) / 64)) ^ 2 = (2 : ℝ) ^ (-(R : ℝ) / 32) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  rw [← pow_le_pow_iff_left₀ (mul_nonneg (by linarith) (Real.rpow_nonneg ht0 _))
    (Real.rpow_nonneg (by norm_num) _) (by norm_num : (2 : ℕ) ≠ 0), mul_pow, h2, h64]
  unfold weightedRigidityBase
  calc
    rigidityBase (R + s) ^ 2 *
          ((2 : ℝ) ^ s * rigidityBase (R + s) * (2 : ℝ) ^ (-((R + s : ℕ) : ℝ) / 16)) =
        (2 : ℝ) ^ s * rigidityBase (R + s) ^ 3 * (2 : ℝ) ^ (-((R + s : ℕ) : ℝ) / 16) := by ring
    _ ≤ (2 : ℝ) ^ ((R : ℝ) / 32) * (2 : ℝ) ^ (-((R + s : ℕ) : ℝ) / 16) :=
      mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by norm_num) _)
    _ ≤ _ := two_rpow_mul_le (by rw [natCast_add_eq]; linarith)

/-- `B y^{128} ≤ 2^{-R/64}`. -/
theorem weighted_large_error_le (hR : 1 ≤ R)
    (hP : (2 : ℝ) ^ (32 * s) * rigidityBase (R + s) ^ 33 * ((24 : ℝ) * R) ^ 8 ≤
      (2 : ℝ) ^ ((R : ℝ) / 32)) :
    rigidityBase (R + s) * weightedLargeBase s R ^ 128 ≤ (2 : ℝ) ^ (-(R : ℝ) / 64) := by
  have h := weighted_pow_mul_le hR hP (e := 32 * s) (i := 33) (j := 0) le_rfl (by norm_num)
    (by norm_num)
  rw [pow_zero, mul_one] at h
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hy : weightedLargeBase s R ^ 128 =
      (2 : ℝ) ^ (32 * s) * rigidityBase (R + s) ^ 32 *
        ((2 : ℝ) ^ (-((R + s : ℕ) : ℝ) / 16 * ((32 : ℕ) : ℝ)) *
          (2 : ℝ) ^ ((R : ℝ) / 32 * ((32 : ℕ) : ℝ))) := by
    rw [show (128 : ℕ) = 4 * 32 by norm_num, pow_mul, weightedLargeBase_pow_four,
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    unfold weightedRigidityBase
    ring
  rw [hy]
  calc
    rigidityBase (R + s) * ((2 : ℝ) ^ (32 * s) * rigidityBase (R + s) ^ 32 *
        ((2 : ℝ) ^ (-((R + s : ℕ) : ℝ) / 16 * ((32 : ℕ) : ℝ)) *
          (2 : ℝ) ^ ((R : ℝ) / 32 * ((32 : ℕ) : ℝ)))) =
        (2 : ℝ) ^ (32 * s) * rigidityBase (R + s) ^ 33 *
          (2 : ℝ) ^ (-((R + s : ℕ) : ℝ) / 16 * ((32 : ℕ) : ℝ)) *
          (2 : ℝ) ^ ((R : ℝ) / 32 * ((32 : ℕ) : ℝ)) := by ring
    _ ≤ (2 : ℝ) ^ ((R : ℝ) / 32) * (2 : ℝ) ^ (-((R + s : ℕ) : ℝ) / 16 * ((32 : ℕ) : ℝ)) *
          (2 : ℝ) ^ ((R : ℝ) / 32 * ((32 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg (by norm_num) _)
    _ ≤ (2 : ℝ) ^ ((R : ℝ) / 32 + -((R + s : ℕ) : ℝ) / 16 * ((32 : ℕ) : ℝ)) *
          (2 : ℝ) ^ ((R : ℝ) / 32 * ((32 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (two_rpow_mul_le le_rfl) (Real.rpow_nonneg (by norm_num) _)
    _ ≤ _ := two_rpow_mul_le (by rw [natCast_add_eq]; push_cast; linarith)

/-- `R^2 2^{-R/2} ≤ 2^{-R/64}`. -/
theorem rank_sq_error_le (hR : 1 ≤ R)
    (hP : (2 : ℝ) ^ (32 * s) * rigidityBase (R + s) ^ 33 * ((24 : ℝ) * R) ^ 8 ≤
      (2 : ℝ) ^ ((R : ℝ) / 32)) :
    (R : ℝ) ^ 2 * (2 : ℝ) ^ (-(R : ℝ) / 2) ≤ (2 : ℝ) ^ (-(R : ℝ) / 64) := by
  have h := weighted_pow_mul_le hR hP (e := 0) (i := 0) (j := 2) (Nat.zero_le _) (by norm_num)
    (by norm_num)
  simp only [pow_zero, one_mul] at h
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hR2 : (R : ℝ) ^ 2 ≤ (24 * (R : ℝ)) ^ 2 := pow_le_pow_left₀ hR0 (by linarith) 2
  calc
    _ ≤ (2 : ℝ) ^ ((R : ℝ) / 32) * (2 : ℝ) ^ (-(R : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right (hR2.trans h) (Real.rpow_nonneg (by norm_num) _)
    _ ≤ _ := two_rpow_mul_le (by linarith)

end Conditions

/-! ### One profile -/

/-- The error of the weighted class sum of one critical profile of rank `R`, apart from the
noncanonical factor `2^{-(c2/2 + v4 + e8)}`. -/
def weightedProfileError (s R : ℕ) : ℝ :=
  canonicalOrderConstant s * (R : ℝ) ^ 2 * (2 : ℝ) ^ (-(R : ℝ) / 2) +
    2 * rigidityBase (R + s) * weightedRigidityBase s R ^ ((1 : ℝ) / 2) *
      (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) / eulerProduct +
    4 * rigidityBase (R + s) * weightedLargeBase s R ^ 128 *
      (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) / eulerProduct ^ 2

/-- The constant of `ε_s(R) = O(2^{-R/64})`. -/
def weightedProfileConstant (s : ℕ) : ℝ :=
  canonicalOrderConstant s + 2 * (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) / eulerProduct +
    4 * (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) / eulerProduct ^ 2

theorem weightedProfileError_le {s R : ℕ} (hR : 1 ≤ R)
    (hP : (2 : ℝ) ^ (32 * s) * rigidityBase (R + s) ^ 33 * ((24 : ℝ) * R) ^ 8 ≤
      (2 : ℝ) ^ ((R : ℝ) / 32)) :
    weightedProfileError s R ≤ weightedProfileConstant s * (2 : ℝ) ^ (-(R : ℝ) / 64) := by
  have hφ := euler_positive
  have hcc := canonicalOrderConstant_pos s
  have hc : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) := Real.rpow_nonneg (by norm_num) _
  have k1 : 0 ≤ 2 * (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) / eulerProduct :=
    div_nonneg (mul_nonneg (by norm_num) hc) hφ.le
  have k2 : 0 ≤ 4 * (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) / eulerProduct ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) hc) (pow_nonneg hφ.le 2)
  have a1 := mul_le_mul_of_nonneg_left (rank_sq_error_le hR hP) hcc.le
  have a2 := mul_le_mul_of_nonneg_left (weighted_rigidity_error_le hR hP) k1
  have a3 := mul_le_mul_of_nonneg_left (weighted_large_error_le hR hP) k2
  unfold weightedProfileError weightedProfileConstant
  calc
    _ = canonicalOrderConstant s * ((R : ℝ) ^ 2 * (2 : ℝ) ^ (-(R : ℝ) / 2)) +
        2 * (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) / eulerProduct *
          (rigidityBase (R + s) * weightedRigidityBase s R ^ ((1 : ℝ) / 2)) +
        4 * (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) / eulerProduct ^ 2 *
          (rigidityBase (R + s) * weightedLargeBase s R ^ 128) := by ring
    _ ≤ canonicalOrderConstant s * (2 : ℝ) ^ (-(R : ℝ) / 64) +
        2 * (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) / eulerProduct *
          (2 : ℝ) ^ (-(R : ℝ) / 64) +
        4 * (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) / eulerProduct ^ 2 *
          (2 : ℝ) ^ (-(R : ℝ) / 64) := add_le_add (add_le_add a1 a2) a3
    _ = _ := by ring

/-- The bijection between the noncanonical subgroups of the profile and of the model. -/
def profileNoncanonicalEquivCritical (p : CriticalProfile) :
    ProfileNoncanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients ≃
      CriticalNoncanonicalModelSubgroups p where
  toFun K := ⟨⟨K.1, K.2.1⟩, fun h ↦ K.2.2 ((profileCanonical_iff_critical p ⟨K.1, K.2.1⟩).mpr h)⟩
  invFun H := ⟨H.1.1, H.1.2, fun h ↦ H.2 ((profileCanonical_iff_critical p H.1).mp h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two-sided bounds on the canonical part and an upper bound on the noncanonical part give the
relative error. -/
theorem abs_orderClass_split_le {Oc On w P G Lc Ce X Y : ℝ} (hw : 0 ≤ w)
    (hlo : w * Lc ≤ Oc) (hhi : Oc ≤ w * (Lc + P * G * X))
    (hLc : |Lc - P * G| ≤ P * G * Ce) (hOn0 : 0 ≤ On) (hOn : On ≤ w * (P * G * Y)) :
    |Oc + On - w * P * G| ≤ w * P * G * (Ce + X + Y) := by
  have h1 := abs_le.mp hLc
  have a1 := mul_le_mul_of_nonneg_left h1.1 hw
  have a2 := mul_le_mul_of_nonneg_left h1.2 hw
  rw [abs_le]
  constructor <;> linarith [a1, a2, hlo, hhi, hOn0, hOn]

/-- The relative error of the weighted class sum of one profile `q` with weight `w`, from the
bounds on its canonical and noncanonical orbits. -/
theorem profileOrderClasses_sub_le (s : ℕ) (q : CriticalProfile) (a w Oc On : ℝ) (hw : 0 ≤ w)
    (hR : 2 ≤ q.rank)
    (hlo : w * ∑ᶠ K : ProfileCanonicalSubgroups (m := q.multiplicity) criticalBinaryQuotients,
      (Nat.card K.1 : ℝ) ^ s ≤ Oc)
    (hhi : Oc ≤ w *
      (∑ᶠ K : ProfileCanonicalSubgroups (m := q.multiplicity) criticalBinaryQuotients,
          (Nat.card K.1 : ℝ) ^ s +
        (2 : ℝ) ^ (s * q.kernelRank) * (2 * rigidityBase (q.rank + s) *
          weightedRigidityBase s q.rank ^ ((1 : ℝ) / 2) *
          (2 : ℝ) ^ (((q.rank + s : ℕ) : ℝ) ^ 2 / 4))))
    (hOn0 : 0 ≤ On)
    (hOn : On ≤ w *
      (∑ᶠ K : ProfileNoncanonicalSubgroups (m := q.multiplicity) criticalBinaryQuotients,
          (Nat.card K.1 : ℝ) ^ s +
        (2 : ℝ) ^ (s * q.kernelRank) *
          (4 * eulerProduct⁻¹ * rigidityBase (q.rank + s) * weightedLargeBase s q.rank ^ 128 *
              (2 : ℝ) ^ (((q.rank + s : ℕ) : ℝ) ^ 2 / 4) +
            2 * scaledWeightedConstant s a * (weightedGaussianSum s q.rank : ℝ) *
              (2 : ℝ) ^ (-((q.c2 : ℝ) / 2 + q.v4 + q.e8))))) :
    |Oc + On - w * (2 : ℝ) ^ (s * q.kernelRank) * (weightedGaussianSum s q.rank : ℝ)| ≤
      w * (2 : ℝ) ^ (s * q.kernelRank) * (weightedGaussianSum s q.rank : ℝ) *
        (weightedProfileError s q.rank +
          (noncanonicalOrderConstant s + 2 * scaledWeightedConstant s a) *
            (2 : ℝ) ^ (-((q.c2 : ℝ) / 2 + q.v4 + q.e8))) := by
  have hφ := euler_positive
  have hφi : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr hφ.le
  have hG : (0 : ℝ) < weightedGaussianSum s q.rank := by
    exact_mod_cast weightedGaussianSum_pos s q.rank
  have hP : (0 : ℝ) < (2 : ℝ) ^ (s * q.kernelRank) := pow_pos (by norm_num) _
  have hPG := mul_pos hP hG
  have hE := two_pow_shifted_quadratic_le s q.rank
  have hB := one_le_rigidityBase (q.rank + s)
  -- The canonical subgroups.
  have hX : (2 : ℝ) ^ (s * q.kernelRank) * (2 * rigidityBase (q.rank + s) *
        weightedRigidityBase s q.rank ^ ((1 : ℝ) / 2) *
        (2 : ℝ) ^ (((q.rank + s : ℕ) : ℝ) ^ 2 / 4)) ≤
      (2 : ℝ) ^ (s * q.kernelRank) * (weightedGaussianSum s q.rank : ℝ) *
        (2 * rigidityBase (q.rank + s) * weightedRigidityBase s q.rank ^ ((1 : ℝ) / 2) *
          (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) / eulerProduct) := by
    have h0 : 0 ≤ 2 * rigidityBase (q.rank + s) * weightedRigidityBase s q.rank ^ ((1 : ℝ) / 2) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (weightedRigidityBase_pos s q.rank).le _)
    calc
      _ ≤ (2 : ℝ) ^ (s * q.kernelRank) * (2 * rigidityBase (q.rank + s) *
          weightedRigidityBase s q.rank ^ ((1 : ℝ) / 2) *
          ((2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) *
            ((weightedGaussianSum s q.rank : ℝ) / eulerProduct))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE h0) hP.le
      _ = _ := by ring
  have hhi' := hhi.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hX) hw)
  have htrans : ∑ᶠ K : ProfileCanonicalSubgroups (m := q.multiplicity) criticalBinaryQuotients,
      (Nat.card K.1 : ℝ) ^ s =
      ∑ᶠ H : CriticalCanonicalModelSubgroups q, (Nat.card H.1.1 : ℝ) ^ s :=
    finsum_comp_equiv (profileCanonicalEquivCritical q)
      (f := fun H : CriticalCanonicalModelSubgroups q ↦ (Nat.card H.1.1 : ℝ) ^ s)
  have hrel := criticalCanonicalModel_orderSum_relative_error s q (by omega)
  rw [← htrans, div_sub_one hPG.ne', abs_div, abs_of_pos hPG, div_le_iff₀ hPG] at hrel
  have hLc := hrel.trans_eq (mul_comm _ _)
  -- The noncanonical subgroups.
  have hLn : ∑ᶠ K : ProfileNoncanonicalSubgroups (m := q.multiplicity) criticalBinaryQuotients,
      (Nat.card K.1 : ℝ) ^ s ≤ (2 : ℝ) ^ (s * q.kernelRank) * (noncanonicalOrderConstant s *
        weightedGaussianSum s q.rank * (2 : ℝ) ^ (-((q.c2 : ℝ) / 2 + q.v4 + q.e8))) := by
    have htr : ∑ᶠ K : ProfileNoncanonicalSubgroups (m := q.multiplicity) criticalBinaryQuotients,
        (Nat.card K.1 : ℝ) ^ s =
        ∑ᶠ H : CriticalNoncanonicalModelSubgroups q, (Nat.card H.1.1 : ℝ) ^ s :=
      finsum_comp_equiv (profileNoncanonicalEquivCritical q)
        (f := fun H : CriticalNoncanonicalModelSubgroups q ↦ (Nat.card H.1.1 : ℝ) ^ s)
    rw [htr]
    exact criticalNoncanonicalModel_orderSum_le s q
  have hY : ∑ᶠ K : ProfileNoncanonicalSubgroups (m := q.multiplicity) criticalBinaryQuotients,
        (Nat.card K.1 : ℝ) ^ s +
      (2 : ℝ) ^ (s * q.kernelRank) *
        (4 * eulerProduct⁻¹ * rigidityBase (q.rank + s) * weightedLargeBase s q.rank ^ 128 *
            (2 : ℝ) ^ (((q.rank + s : ℕ) : ℝ) ^ 2 / 4) +
          2 * scaledWeightedConstant s a * (weightedGaussianSum s q.rank : ℝ) *
            (2 : ℝ) ^ (-((q.c2 : ℝ) / 2 + q.v4 + q.e8))) ≤
      (2 : ℝ) ^ (s * q.kernelRank) * (weightedGaussianSum s q.rank : ℝ) *
        (4 * rigidityBase (q.rank + s) * weightedLargeBase s q.rank ^ 128 *
            (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) / eulerProduct ^ 2 +
          (noncanonicalOrderConstant s + 2 * scaledWeightedConstant s a) *
            (2 : ℝ) ^ (-((q.c2 : ℝ) / 2 + q.v4 + q.e8))) := by
    have hy0 : 0 ≤ 4 * eulerProduct⁻¹ * rigidityBase (q.rank + s) *
        weightedLargeBase s q.rank ^ 128 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hφi) (by linarith))
        (pow_nonneg (weightedLargeBase_nonneg s q.rank) _)
    have h1 := mul_le_mul_of_nonneg_left hE hy0
    calc
      _ ≤ (2 : ℝ) ^ (s * q.kernelRank) * (noncanonicalOrderConstant s *
            weightedGaussianSum s q.rank * (2 : ℝ) ^ (-((q.c2 : ℝ) / 2 + q.v4 + q.e8))) +
          (2 : ℝ) ^ (s * q.kernelRank) *
            (4 * eulerProduct⁻¹ * rigidityBase (q.rank + s) * weightedLargeBase s q.rank ^ 128 *
                ((2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) *
                  ((weightedGaussianSum s q.rank : ℝ) / eulerProduct)) +
              2 * scaledWeightedConstant s a * (weightedGaussianSum s q.rank : ℝ) *
                (2 : ℝ) ^ (-((q.c2 : ℝ) / 2 + q.v4 + q.e8))) :=
        add_le_add hLn (mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) hP.le)
      _ = _ := by ring
  have hOn' := hOn.trans (mul_le_mul_of_nonneg_left hY hw)
  refine (abs_orderClass_split_le hw hlo hhi' hLc hOn0 hOn').trans_eq ?_
  unfold weightedProfileError
  ring

/-- The weighted class sum of one critical profile is `w(p) 2^{st} G_R(s)` up to the relative
error `ε_s(R) + V 2^{-(c2/2 + v4 + e8)}`. -/
theorem criticalProfileOrderClasses_sub_le (s : ℕ) (p : CriticalProfile) (a : ℝ)
    (hR : 2 ≤ p.rank) (ht : weightedRigidityBase s p.rank ≤ 1)
    (hcan : (p.rank : ℝ) * 12 * weightedRigidityBase s p.rank ^ ((1 : ℝ) / 4) ≤ 1 / 2)
    (hy : weightedLargeBase s p.rank ≤ 1)
    (hnon : (p.rank : ℝ) * 12 * Real.sqrt (weightedLargeBase s p.rank) ≤ 1 / 2)
    (ha : 72 * ((24 : ℝ) * p.rank) ^ 256 ≤ (2 : ℝ) ^ a) :
    |criticalProfileInvariantClasses p (orderInvariant fun n ↦ (n : ℝ) ^ s) -
        (p.classWeight : ℝ) * (2 : ℝ) ^ (s * p.kernelRank) * (weightedGaussianSum s p.rank : ℝ)| ≤
      (p.classWeight : ℝ) * (2 : ℝ) ^ (s * p.kernelRank) * (weightedGaussianSum s p.rank : ℝ) *
        (weightedProfileError s p.rank +
          (noncanonicalOrderConstant s + 2 * scaledWeightedConstant s a) *
            (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) := by
  have hsplit := sum_orbitProfile_orbits_split (ProfileCanonical criticalBinaryQuotients)
    (orbitProfileFull_family_natural p.multiplicity criticalActionSubgroup)
    (profileCanonicalFull_natural criticalBinaryQuotients)
    (profileNoncanonicalFull_natural criticalBinaryQuotients)
    (isGroupInvariant_orderInvariant fun n ↦ (n : ℝ) ^ s)
  unfold criticalProfileInvariantClasses
  rw [hsplit]
  exact profileOrderClasses_sub_le s p a _ _ _ (classWeight_nonneg p) hR
    (canonicalOrbits_orderSum_ge p s) (canonicalOrbits_orderSum_le p s ht hcan)
    (finsum_nonneg fun _ ↦ pow_nonneg (Nat.cast_nonneg _) s)
    (noncanonicalOrbits_orderSum_le_classWeight p s a hR ht hy hnon ha)

/-! ### All profiles -/

/-- `w(p) 2^{st} = 2^R w_{s+1}(p)`, where `w_{s+1}(p)` is the weight of the order sums. -/
theorem classWeight_mul_two_pow (s : ℕ) (p : CriticalProfile) :
    (p.classWeight : ℝ) * (2 : ℝ) ^ (s * p.kernelRank) =
      (2 : ℝ) ^ p.rank * orderProfileWeight (s + 1) p := by
  rw [classWeight_eq_orderProfileWeight]
  unfold orderProfileWeight
  rw [show (s + 1) * p.kernelRank = s * p.kernelRank + 1 * p.kernelRank by ring, pow_add]
  ring

/-- `2^R` times the coefficient of the order sums at `s + 1` is `c̃_R(s)`. -/
theorem two_pow_mul_orderProfileCoefficient (s R : ℕ) :
    (2 : ℝ) ^ R * orderProfileCoefficient (s + 1) R = (classCriticalCoefficient s R : ℝ) := by
  rw [orderProfileCoefficient_eq]
  unfold weightedCriticalCoefficient classCriticalCoefficient
  have h := quarticCoefficient_mul_two_pow (1 / 2) (1 / 24 + 2 ^ (s + 1) / 8) (2 ^ (s + 1) / 384) R
  have e1 : (2 : ℚ) * (1 / 2) = 1 := by norm_num
  have e2 : (4 : ℚ) * (1 / 24 + 2 ^ (s + 1) / 8) = 1 / 6 + 2 ^ s := by ring
  have e3 : (16 : ℚ) * (2 ^ (s + 1) / 384) = 2 ^ s / 12 := by ring
  rw [e1, e2, e3] at h
  rw [← h]
  push_cast
  ring

/-- `∑_p w(p) 2^{st} = c̃_R(s)`. -/
theorem sum_classWeight_mul_two_pow (s R : ℕ) :
    ∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) * (2 : ℝ) ^ (s * p.kernelRank) =
      (classCriticalCoefficient s R : ℝ) := by
  rw [← two_pow_mul_orderProfileCoefficient]
  unfold orderProfileCoefficient
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [classWeight_mul_two_pow, (mem_criticalProfiles R p).mp hp]

/-- The factor `2^{-(c2/2 + v4 + e8)}` costs `O(2^{-3R/16})` in the sum. -/
theorem sum_classWeight_perturbed_le (s R : ℕ) {A : ℝ}
    (h : perturbedOrderCoefficient (s + 1) R ≤
      A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) * orderProfileCoefficient (s + 1) R) :
    ∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) * (2 : ℝ) ^ (s * p.kernelRank) *
        (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)) ≤
      A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) * (classCriticalCoefficient s R : ℝ) := by
  have hrank : ∀ p ∈ criticalProfiles R, (p.classWeight : ℝ) * (2 : ℝ) ^ (s * p.kernelRank) *
      (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)) =
      (2 : ℝ) ^ R * (orderProfileWeight (s + 1) p *
        (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) := by
    intro p hp
    rw [classWeight_mul_two_pow, (mem_criticalProfiles R p).mp hp]
    ring
  rw [Finset.sum_congr rfl hrank, ← Finset.mul_sum, ← two_pow_mul_orderProfileCoefficient]
  calc
    _ = (2 : ℝ) ^ R * perturbedOrderCoefficient (s + 1) R := rfl
    _ ≤ (2 : ℝ) ^ R * (A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) * orderProfileCoefficient (s + 1) R) :=
      mul_le_mul_of_nonneg_left h (pow_nonneg (by norm_num) _)
    _ = _ := by ring

/-- The weighted class sum of the critical subgroups of `S_{2R}` is the sum over the profiles. -/
theorem criticalClassMoment_even_eq (s R : ℕ) :
    criticalClassMoment s (2 * R) =
      ∑ p ∈ criticalProfiles R,
        criticalProfileInvariantClasses p (orderInvariant fun n ↦ (n : ℝ) ^ s) := by
  rw [← evenCriticalClasses_invariantSum R (isGroupInvariant_orderInvariant fun n ↦ (n : ℝ) ^ s),
    ← criticalClassInvariantSum_even R (isGroupInvariant_orderInvariant fun n ↦ (n : ℝ) ^ s)]
  unfold criticalClassMoment
  refine finsum_congr fun H ↦ ?_
  unfold classTerm orderInvariant
  beta_reduce
  ring

/-- The relative error from the profile sum. -/
theorem relative_error_of_profile_sum {M G C Z V S A δ ε K₁ K₂ : ℝ} (hG : 0 < G) (hC : 0 < C)
    (hV : 0 ≤ V) (hsum : |M - C * G| ≤ G * Z * C + G * V * S) (hS : S ≤ A * δ * C)
    (hZ : Z ≤ K₁ * ε) (hVA : V * (A * δ) ≤ K₂ * ε) :
    |M / (G * C) - 1| ≤ (K₁ + K₂) * ε := by
  have hGC := mul_pos hG hC
  rw [div_sub_one hGC.ne', abs_div, abs_of_pos hGC, div_le_iff₀ hGC]
  have e : G * C = C * G := mul_comm _ _
  rw [e]
  have b1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ hG.le) hC.le
  have b2 := mul_le_mul_of_nonneg_left hS (mul_nonneg hG.le hV)
  have b3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVA hG.le) hC.le
  refine hsum.trans ?_
  linarith [b1, b2, b3]

theorem classBenchmark_even (s R : ℕ) :
    classBenchmark s (2 * R) =
      (weightedGaussianSum s R : ℝ) * (classCriticalCoefficient s R : ℝ) := by
  have hm : halfDegree (2 * R) = R := by unfold halfDegree; omega
  have hp : parity (2 * R) = 0 := by unfold parity; omega
  unfold classBenchmark
  rw [hm, hp]
  congr 1
  simp [classParityCoefficient]

/-- The class sum of the critical subgroups of `S_{2R}` with weight `|H|^s` is
`G_R(s) c̃_R(s) (1 + O(2^{-R/64}))`. -/
theorem evenCriticalClassMoment_relative_error (s : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      |criticalClassMoment s (2 * R) /
          ((weightedGaussianSum s R : ℝ) * (classCriticalCoefficient s R : ℝ)) - 1| ≤
        K * (2 : ℝ) ^ (-(R : ℝ) / 64) := by
  obtain ⟨A, hA, hcoef⟩ := perturbedOrderCoefficient_le (s + 1)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((eventually_weightedRigidity_pow_le s).and eventually_parameter_le)
  have hφ := euler_positive
  have hH := halfLatticeGaussianSum_pos
  have hc : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hcc := canonicalOrderConstant_pos s
  have hnc := noncanonicalOrderConstant_pos s
  have hK₁ : 0 < weightedProfileConstant s := by
    unfold weightedProfileConstant
    have : 0 < 2 * (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) / eulerProduct :=
      div_pos (by linarith) hφ
    have : 0 < 4 * (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) / eulerProduct ^ 2 :=
      div_pos (by linarith) (pow_pos hφ 2)
    linarith
  have hK₂0 : 0 ≤ 8 * halfLatticeGaussianSum * (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) /
      eulerProduct ^ 4 * A :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hH.le) hc.le)
      (pow_nonneg hφ.le 4)) hA.le
  refine ⟨weightedProfileConstant s + (noncanonicalOrderConstant s * A +
      8 * halfLatticeGaussianSum * (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) /
        eulerProduct ^ 4 * A),
    by linarith [mul_pos hnc hA], max N₁ 25, fun R hR ↦ ?_⟩
  have hR₁ : N₁ ≤ R := le_trans (le_max_left _ _) hR
  have hR25 : 25 ≤ R := le_trans (le_max_right _ _) hR
  obtain ⟨hP, ha⟩ := hN₁ R hR₁
  have hR1 : 1 ≤ R := by omega
  have hR2 : 2 ≤ R := by omega
  have ht := weightedRigidityBase_le_one hR1 hP
  have hcan := weighted_canonical_small hR1 hP
  have hy := weightedLargeBase_le_one hR1 hP
  have hnon := weighted_noncanonical_small hR1 hP
  have hG : (0 : ℝ) < weightedGaussianSum s R := by exact_mod_cast weightedGaussianSum_pos s R
  have hC : (0 : ℝ) < classCriticalCoefficient s R := by
    exact_mod_cast classCriticalCoefficient_pos s R
  have hV : 0 ≤ noncanonicalOrderConstant s +
      2 * scaledWeightedConstant s (criticalClassParameter R) := by
    have := scaledWeightedConstant_nonneg s (criticalClassParameter R)
    linarith
  have hsum := sum_profile_weighted_error_le (s := criticalProfiles R)
    (fun p ↦ criticalProfileInvariantClasses p (orderInvariant fun n ↦ (n : ℝ) ^ s))
    (fun p ↦ (p.classWeight : ℝ) * (2 : ℝ) ^ (s * p.kernelRank))
    (fun _ ↦ (weightedGaussianSum s R : ℝ))
    (fun p ↦ (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) (G := (weightedGaussianSum s R : ℝ))
    (Z := weightedProfileError s R)
    (V := noncanonicalOrderConstant s + 2 * scaledWeightedConstant s (criticalClassParameter R))
    (B := 1) fun p hp ↦ by
      have hpR := (mem_criticalProfiles R p).mp hp
      have h := criticalProfileOrderClasses_sub_le s p (criticalClassParameter R)
        (by rw [hpR]; exact hR2) (by rw [hpR]; exact ht) (by rw [hpR]; exact hcan)
        (by rw [hpR]; exact hy) (by rw [hpR]; exact hnon) (by rw [hpR]; exact ha)
      rw [hpR] at h
      rw [one_mul]
      exact h
  beta_reduce at hsum
  rw [← criticalClassMoment_even_eq s R, ← Finset.sum_mul, sum_classWeight_mul_two_pow,
    one_mul] at hsum
  have hpert := sum_classWeight_perturbed_le s R (hcoef R)
  have h316 : (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) ≤ (2 : ℝ) ^ (-(R : ℝ) / 64) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    linarith
  have hpar := parameter_error_le hR25
  have hVA : (noncanonicalOrderConstant s +
        2 * scaledWeightedConstant s (criticalClassParameter R)) *
        (A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16)) ≤
      (noncanonicalOrderConstant s * A +
        8 * halfLatticeGaussianSum * (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) /
          eulerProduct ^ 4 * A) * (2 : ℝ) ^ (-(R : ℝ) / 64) := by
    have e : (noncanonicalOrderConstant s +
          2 * scaledWeightedConstant s (criticalClassParameter R)) *
          (A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16)) =
        noncanonicalOrderConstant s * A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) +
          8 * halfLatticeGaussianSum * (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) /
            eulerProduct ^ 4 * A *
            ((2 : ℝ) ^ ((criticalClassParameter R + 1) ^ 2 / 3) *
              (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16)) := by
      unfold scaledWeightedConstant
      ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left h316 (mul_nonneg hnc.le hA.le)
    have h2 := mul_le_mul_of_nonneg_left hpar hK₂0
    calc
      _ ≤ noncanonicalOrderConstant s * A * (2 : ℝ) ^ (-(R : ℝ) / 64) +
          8 * halfLatticeGaussianSum * (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) /
            eulerProduct ^ 4 * A * (2 : ℝ) ^ (-(R : ℝ) / 64) := add_le_add h1 h2
      _ = _ := by ring
  exact relative_error_of_profile_sum hG hC hV hsum hpert (weightedProfileError_le hR1 hP) hVA

end SymmetricSubgroupAsymptotics
