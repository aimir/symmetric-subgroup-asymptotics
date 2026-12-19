import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineImprimitiveGenericMargin
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineImprimitivePrimeMargin
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineImprimitiveSmallExhaustion
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineImprimitiveDegreeTwoExhaustion
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineImprimitiveDegreeThreeExhaustion
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineImprimitiveDegreeFourS4Exhaustion

/-!
# Complete numerical exhaustion of imprimitive affine components

The degree of a literal primitive affine component is a prime power.  Below
twenty-five there are exactly thirteen possibilities.  The preceding
capacity files close every block count in those degrees except for the
explicit finite affine-frame cells recorded here; degree at least twenty-five
is uniform.

This file is only the numerical classifier.  The companion exceptional-cell
bridge must send every value of `ImprimitiveAffineCapacityException` to an
already integrated ambient owner.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics

/-- Prime-power degrees between two and twenty-four. -/
theorem primePower_two_to_twentyFour_classification
    {r p d : ℕ} (hp : p.Prime) (hr : r = p ^ d)
    (hr2 : 2 ≤ r) (hr25 : r < 25) :
    r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 7 ∨ r = 8 ∨
      r = 9 ∨ r = 11 ∨ r = 13 ∨ r = 16 ∨ r = 17 ∨
      r = 19 ∨ r = 23 := by
  have hd1 : 1 ≤ d := by
    by_contra hd
    have hd0 : d = 0 := by omega
    norm_num [hr, hd0] at hr2
  have hp25 : p < 25 := by
    have hp_le : p ≤ r := by
      calc
        p = p ^ 1 := by simp
        _ ≤ p ^ d := Nat.pow_le_pow_right hp.one_le hd1
        _ = r := hr.symm
    omega
  have hd5 : d < 5 := by
    by_contra hd
    have h5d : 5 ≤ d := by omega
    have hbase : 2 ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left hp.two_le 5
    have hexp : p ^ 5 ≤ p ^ d := Nat.pow_le_pow_right hp.one_le h5d
    have : 32 ≤ r := by
      rw [hr]
      norm_num at hbase
      exact hbase.trans hexp
    omega
  subst r
  interval_cases p <;> interval_cases d
  all_goals norm_num at hp
  all_goals norm_num at hr2
  all_goals norm_num at hr25
  all_goals norm_num

namespace Non2UnipotentPrefixFiniteMenu
namespace PrimitiveAffineImprimitiveBlockTransfer

/-- The exact cells not closed by the affine chief-capacity inequality.
Each constructor retains the literal local degree and exact finite
block-count predicate needed by the corresponding physical owner. -/
inductive ImprimitiveAffineCapacityException
    (r s : ℕ) : Prop
  | degreeTwo (hr : r = 2)
      (hs : ComponentSource.IsDegreeTwoAffineExceptionalBlockCount s)
  | degreeThree (hr : r = 3)
      (hs : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 6 ∨ s = 8 ∨ s = 12 ∨ s = 18)
  | degreeFour (hr : r = 4)
      (hs : ComponentSource.IsDegreeFourTwentyFourExceptionalBlockCount s)
  | degreeFive (hr : r = 5)
      (hs : s = 2 ∨ s = 3 ∨ s = 4)
  | degreeEight (hr : r = 8)
      (hs : s = 2 ∨ s = 4 ∨ s = 6)
  | degreeNine (hr : r = 9)
      (hs : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 6 ∨ s = 12)
  | degreeSixteen (hr : r = 16)
      (hs : s = 2 ∨ s = 4)

end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end
