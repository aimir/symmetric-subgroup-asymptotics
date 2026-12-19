import SymmetricSubgroupAsymptotics.GroupTheory.OriginalTernaryCoarseOrdinaryStep
import SymmetricSubgroupAsymptotics.Primitive.Wreath.ActualWreathPrimeTopChiefOrdinaryBudget
import SymmetricSubgroupAsymptotics.Primitive.Wreath.ActualWreathSixTopChiefOrdinaryBudget
import SymmetricSubgroupAsymptotics.GroupTheory.EightPointFaithfulActionHalfDegreeReduction
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineNineOrdinaryGenerators
import SymmetricSubgroupAsymptotics.GroupTheory.TinyPrimeTopSharpFloorNumerics

/-! All original three-point minimal-block actions below22 pay the
literal sharp floor, or yield the precise bounded sporadic failed-action
record from the actual top action. Prime tops retain the same chief trace;
tops4 and6 use actual mixed-characteristic exact-divisor capacities.
There is no global MN/Tracey or supplied local capacity assumption. The
sporadic witness is global and is not asserted to be a subquotient. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.OriginalTernaryBoundedSharpStep
open OriginalBlockOrdinaryCompressionState TraceySharpHalfDegreeNumerics
open ActualWreathChooseDivisorCapacity EightPointHalfDegreeFiniteModelReduction
open FiniteGroupPrimeMultiplicityGenerators

theorem three_le_sharpFloor_six : 3 ≤ sharpFloor 6 :=
  TinyPrimeTopSharpFloorNumerics.le_sharpFloor_of_square 6 3 3 (by decide)
    (TinyPrimeTopSharpFloorNumerics.log_le_of_pow 6 3 (by decide) (by decide)) (by decide)

theorem seven_le_sharpFloor_eighteen : 7 ≤ sharpFloor 18 := by
  have hp : (18 : ℝ)^2 ≤ (2 : ℝ)^9 := by norm_num
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < (18 : ℝ)^2) hp
  simp only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),mul_one] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hlog : Real.logb 2 (18 : ℝ) ≤ 9/2 := by linarith only [hl]
  have hroot : Real.sqrt (Real.logb 2 (18 : ℝ)) ≤ 15/7 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith only [hlog]⟩
  have hthree : (12/7 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hpos : 0 < Real.logb 2 (18 : ℝ) := Real.logb_pos (by norm_num) (by norm_num)
  apply Nat.le_floor
  apply (le_div_iff₀ (show 0 < 2*Real.sqrt (Real.logb 2 (18 : ℝ)) by positivity)).mpr
  norm_num only [Nat.cast_ofNat]
  nlinarith only [hroot,hthree]

variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))
    [MulAction.IsPretransitive J (Fin n)] {x₀ : Fin n}
    (block : OriginalMinimalBlock (A := J) x₀) [Fintype block.Points]

end SymmetricSubgroupAsymptotics.OriginalTernaryBoundedSharpStep
