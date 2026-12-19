import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineDegreeEightSixteenSocleGenerators
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeFour.PrimitiveAffineDegreeFourFiveCharacterIntervalSource

/-!
# Character-interval sources for affine degrees eight and sixteen

The structural files prove the sharp whole-socle normal-generator budgets
for the five soluble exceptional cells.  This file performs only the common
Zmud character conversion, the fixed-width arithmetic, and the dispatch
from the numerical affine exception.  The literal translation intersection,
block action, and every quotient below it remain unchanged.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu
namespace PrimitiveAffineImprimitiveBlockTransfer

variable {w : ℕ} {U : PreE7NonPairActionClass w}
  {basePoint : Fin w}
  (block : OriginalMinimalBlock
    (A := preE7NonPairAction w U) basePoint)
  (P : PrimitiveAffineProfile block.Component block.Fibre)
  [Nontrivial block.Fibre]

private theorem logb_two_five_lt_seven_thirds_816 :
    Real.logb 2 5 < (7 : ℝ) / 3 := by
  have hp : (5 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (7 : ℕ) := by norm_num
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < (5 : ℝ) ^ (3 : ℕ)) hp
  simp only [Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2 (by
    simpa only [mul_comm] using! hlog)

theorem degreeEight_quotientDegree_eq_seven_mul
    (hr : Nat.card block.Fibre = 8) :
    quotientDegree block = 7 * Nat.card block.Points := by
  rw [quotientDegree_eq, hr]

theorem degreeSixteen_quotientDegree_eq_fifteen_mul
    (hr : Nat.card block.Fibre = 16) :
    quotientDegree block = 15 * Nat.card block.Points := by
  rw [quotientDegree_eq, hr]

theorem degreeEight_comparator_margin_of_width
    (s : ℕ) (hs : 2 ≤ s) :
    preE7CharacterRho * ((8 * s : ℕ) : ℝ) ≤
      ((evenWidth (8 * s) : ℝ) - (max 2 (7 * s) : ℕ)) / 8 := by
  have hhalf : halfDegree (8 * s) = 4 * s := by
    unfold halfDegree
    omega
  have heven : evenWidth (8 * s) = 8 * s := by
    unfold evenWidth
    rw [hhalf]
    omega
  have hmax : max 2 (7 * s) = 7 * s := max_eq_right (by omega)
  rw [heven, hmax]
  unfold preE7CharacterRho
  push_cast
  nlinarith

theorem degreeSixteen_comparator_margin_of_width
    (s : ℕ) (hs : 2 ≤ s) :
    preE7CharacterRho * ((16 * s : ℕ) : ℝ) ≤
      ((evenWidth (16 * s) : ℝ) - (max 2 (15 * s) : ℕ)) / 8 := by
  have hhalf : halfDegree (16 * s) = 8 * s := by
    unfold halfDegree
    omega
  have heven : evenWidth (16 * s) = 16 * s := by
    unfold evenWidth
    rw [hhalf]
    omega
  have hmax : max 2 (15 * s) = 15 * s := max_eq_right (by omega)
  rw [heven, hmax]
  unfold preE7CharacterRho
  push_cast
  nlinarith

theorem degreeEight_theta_window_of_width
    (s : ℕ) :
    (s : ℝ) * (Real.logb 2 5 / 3) ≤
      preE7CharacterWindow (8 * s) := by
  have hcoefficient : Real.logb 2 5 / 3 ≤ (7 : ℝ) / 9 := by
    linarith [logb_two_five_lt_seven_thirds_816]
  have hmul := mul_le_mul_of_nonneg_left hcoefficient
    (Nat.cast_nonneg s)
  have hhalf : halfDegree (8 * s) = 4 * s := by
    unfold halfDegree
    omega
  apply hmul.trans
  rw [preE7CharacterWindow, hhalf]
  unfold preE7CharacterRho
  push_cast
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := by positivity
  nlinarith [hs0]

theorem degreeSixteen_theta_window_of_width
    (s : ℕ) :
    ((2 * s : ℕ) : ℝ) * (Real.logb 2 5 / 3) ≤
      preE7CharacterWindow (16 * s) := by
  have hcoefficient : Real.logb 2 5 / 3 ≤ (7 : ℝ) / 9 := by
    linarith [logb_two_five_lt_seven_thirds_816]
  have hmul := mul_le_mul_of_nonneg_left hcoefficient
    (show (0 : ℝ) ≤ ((2 * s : ℕ) : ℝ) by positivity)
  have hhalf : halfDegree (16 * s) = 8 * s := by
    unfold halfDegree
    omega
  apply hmul.trans
  rw [preE7CharacterWindow, hhalf]
  unfold preE7CharacterRho
  push_cast
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := by positivity
  nlinarith [hs0]

end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end
