import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineNonsolubleSource
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineMediumOddSource

/-!
# Sharper nonsoluble affine numerics below degree 128

The general large-degree comparison deliberately uses a coarse linear bound
for `log₂ w`.  At degrees 32, 49, 64 and 81 the integral composition charge
from the actual chief trace gives a stronger bound.  These are direct
consequences of the published primitive composition-length inequality.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics

private theorem fixedTargetCompositionGamma_lt_eight_fifteenths :
    fixedTargetCompositionGamma < (8 : ℝ) / 15 := by
  unfold fixedTargetCompositionGamma
  have h := RepeatedMarkerProfileBound.logb_two_three_lt
  linarith

namespace PrimitiveAffineProfile

variable {L Ω : Type} [Group L] [Finite L] [MulAction L Ω] [Finite Ω]
  [Nontrivial Ω] [FaithfulSMul L Ω]
  (P : PrimitiveAffineProfile L Ω)

/-- An integral bound on the number of abelian complement edges gives the
exact physical exponent margin once its elementary numerical inequality is
checked. -/
theorem nonsolubleEnvelope_exponent_margin_of_abelianLength
    {G : Type} [Group G] [Finite G]
    {w A : ℕ} (T : FixedTargetCompositionTrace G)
    (hlen : T.envelope.abelianLength ≤ A)
    (hnum : Non2UnipotentPrefixFiniteMenu.preE7CharacterRho * w +
        ((8 : ℝ) / 15) * (A + (1 : ℝ) / 2) ≤
      ((evenWidth w : ℝ) - 2) / 8) :
    Non2UnipotentPrefixFiniteMenu.preE7CharacterRho * w ≤
      ((evenWidth w : ℝ) - 2) / 8 -
        (fixedTargetCompositionGamma * T.envelope.abelianLength +
          P.bottomHalfSlope) := by
  have hgamma0 : 0 ≤ fixedTargetCompositionGamma := by
    unfold fixedTargetCompositionGamma
    have := half_le_logThreeThird
    linarith
  have hlenR : (T.envelope.abelianLength : ℝ) ≤ A := by
    exact_mod_cast hlen
  have hab : fixedTargetCompositionGamma * T.envelope.abelianLength ≤
      fixedTargetCompositionGamma * A :=
    mul_le_mul_of_nonneg_left hlenR hgamma0
  have hbottom := P.bottomHalfSlope_le_fixedTargetGamma_half
  have heta : fixedTargetCompositionGamma * T.envelope.abelianLength +
      P.bottomHalfSlope ≤
      fixedTargetCompositionGamma * (A + (1 : ℝ) / 2) := by
    calc
      _ ≤ fixedTargetCompositionGamma * A +
          fixedTargetCompositionGamma / 2 := add_le_add hab hbottom
      _ = _ := by ring
  have hbracket : 0 ≤ (A : ℝ) + 1 / 2 := by positivity
  have hgamma := fixedTargetCompositionGamma_lt_eight_fifteenths
  have heta' := heta.trans
    (mul_le_mul_of_nonneg_right hgamma.le hbracket)
  nlinarith

end PrimitiveAffineProfile

private theorem logb_two_thirtyTwo : Real.logb 2 (32 : ℝ) = 5 := by
  rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  norm_num

private theorem logb_two_sixtyFour : Real.logb 2 (64 : ℝ) = 6 := by
  rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  norm_num

private theorem logb_two_fortyNine_lt :
    Real.logb 2 (49 : ℝ) < (45 : ℝ) / 8 := by
  have hpowNat : 7 ^ 16 < 2 ^ 45 := by norm_num
  have hpow : ((7 : ℝ) ^ (16 : ℕ)) < (2 : ℝ) ^ (45 : ℕ) := by
    exact_mod_cast hpowNat
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (pow_pos (by norm_num : (0 : ℝ) < 7) 16) hpow
  rw [Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
  have h49 : Real.logb 2 (49 : ℝ) = 2 * Real.logb 2 7 := by
    rw [show (49 : ℝ) = 7 ^ (2 : ℕ) by norm_num, Real.logb_pow]
    norm_num
  rw [h49]
  norm_num at hlog ⊢
  linarith

private theorem logb_two_eightyOne_lt :
    Real.logb 2 (81 : ℝ) < 7 := by
  have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 81) (by norm_num : (81 : ℝ) < 128)
  rw [show (128 : ℝ) = 2 ^ (7 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at h
  norm_num at h ⊢
  exact h

end SymmetricSubgroupAsymptotics

end
