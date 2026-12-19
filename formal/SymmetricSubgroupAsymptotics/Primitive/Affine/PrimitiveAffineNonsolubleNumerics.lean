import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineNonsolubleFibreEnvelope
import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7NonsolublePrimitiveAffine

/-!
# Numerical margin for nonsoluble primitive-affine actions

The exponent in the complete fibre envelope is compared with the published
primitive composition-length bound.  From degree `128` onward a completely
elementary logarithm estimate puts it inside the global pre-`E7` window.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineProfile

variable {L Ω : Type} [Group L] [Finite L] [MulAction L Ω] [Finite Ω]
  [Nontrivial Ω] [FaithfulSMul L Ω]
  (P : PrimitiveAffineProfile L Ω)

omit [Finite L] [Finite Ω] [Nontrivial Ω] [FaithfulSMul L Ω] in
theorem bottomHalfSlope_le_fixedTargetGamma_half :
    P.bottomHalfSlope ≤ fixedTargetCompositionGamma / 2 := by
  have h := prime_log_slope_le_fixedTargetGamma P.p P.p_prime
  unfold bottomHalfSlope
  calc
    Real.logb 2 P.p / (2 * (P.p : ℝ)) =
        (Real.logb 2 P.p / P.p) / 2 := by ring
    _ ≤ fixedTargetCompositionGamma / 2 := by gcongr

end PrimitiveAffineProfile

private theorem sixteen_mul_add_fifteen_le_pow
    {n : ℕ} (hn : 8 ≤ n) : 16 * n + 15 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      calc
        16 * (n + 1) + 15 ≤ 2 * (16 * n + 15) := by omega
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

/-- A convenient elementary linear bound for the binary logarithm. -/
theorem logb_two_nat_le_sixteenth {w : ℕ} (hw : 128 ≤ w) :
    Real.logb 2 w ≤ (w : ℝ) / 16 := by
  have hdiv : 8 ≤ w / 16 := by omega
  have hrem : w ≤ 16 * (w / 16) + 15 := by omega
  have hpow : w ≤ 2 ^ (w / 16) :=
    hrem.trans (sixteen_mul_add_fifteen_le_pow hdiv)
  have hclog : Nat.clog 2 w ≤ w / 16 :=
    Nat.clog_le_of_le_pow hpow
  calc
    Real.logb 2 w ≤ (⌈Real.logb 2 w⌉₊ : ℝ) := Nat.le_ceil _
    _ = (Nat.clog 2 w : ℝ) := by
      norm_cast
    _ ≤ (w / 16 : ℕ) := by exact_mod_cast hclog
    _ ≤ (w : ℝ) / 16 := Nat.cast_div_le

private theorem fixedTargetCompositionGamma_lt_eight_fifteenths :
    fixedTargetCompositionGamma < (8 : ℝ) / 15 := by
  unfold fixedTargetCompositionGamma
  have h := RepeatedMarkerProfileBound.logb_two_three_lt
  linarith

end SymmetricSubgroupAsymptotics

end
