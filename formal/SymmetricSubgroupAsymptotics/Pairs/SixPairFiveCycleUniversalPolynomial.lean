import SymmetricSubgroupAsymptotics.Pairs.SixPairFiveCycleUniversalColumn
import SymmetricSubgroupAsymptotics.Pairs.SixPairPrimitiveAllNormalB6

/-! The common five-cycle polynomial applies to EVERY mover of its unique
fixed point. Matrix data are therefore proved, rather than supplied per
stored action. The actual original correlated kernel is unchanged. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SixPairFiveCycleUniversalPolynomial
open BinarySixPointFiveCyclePolynomial Non2UnipotentPrefixFiniteMenu

theorem matrix (q : Equiv.Perm (Fin 6)) (hq : q 5≠5) (i x : Fin 6) :
    actualOperator representation SixPointFiveCyclePrimitive.cycle q (Pi.single i 1) x=
      operator 0 (Pi.single i 1) x := by
  fin_cases i
  · exact column0 q hq x
  · exact column1 q hq x
  · exact column2 q hq x
  · exact column3 q hq x
  · exact column4 q hq x
  · exact column5 q hq x

end SymmetricSubgroupAsymptotics.SixPairFiveCycleUniversalPolynomial
