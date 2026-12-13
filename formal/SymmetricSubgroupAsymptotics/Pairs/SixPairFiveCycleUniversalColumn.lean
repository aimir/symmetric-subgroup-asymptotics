import SymmetricSubgroupAsymptotics.Binary.BinarySixPointFiveCyclePolynomial
import SymmetricSubgroupAsymptotics.GroupTheory.SixPointFiveCyclePrimitive
import Mathlib.Data.Fintype.Perm
section

/-! Small selected finite polynomial check: basis column 0, six output
coordinates, and the720 actual permutations of six points. No subgroups,
normal census, generated-group exporter, or owner classification occurs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SixPairFiveCycleUniversalPolynomial
open BinarySixPointFiveCyclePolynomial

theorem column0 (q : Equiv.Perm (Fin 6)) (hq : q 5≠5) (x : Fin 6) :
    actualOperator representation SixPointFiveCyclePrimitive.cycle q (Pi.single 0 1) x=
      operator 0 (Pi.single 0 1) x := by
  revert q x
  decide +kernel

end SymmetricSubgroupAsymptotics.SixPairFiveCycleUniversalPolynomial

end

end

section

/-! Small selected finite polynomial check: basis column 1, six output
coordinates, and the720 actual permutations of six points. No subgroups,
normal census, generated-group exporter, or owner classification occurs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SixPairFiveCycleUniversalPolynomial
open BinarySixPointFiveCyclePolynomial

theorem column1 (q : Equiv.Perm (Fin 6)) (hq : q 5≠5) (x : Fin 6) :
    actualOperator representation SixPointFiveCyclePrimitive.cycle q (Pi.single 1 1) x=
      operator 0 (Pi.single 1 1) x := by
  revert q x
  decide +kernel

end SymmetricSubgroupAsymptotics.SixPairFiveCycleUniversalPolynomial

end

end

section

/-! Small selected finite polynomial check: basis column 2, six output
coordinates, and the720 actual permutations of six points. No subgroups,
normal census, generated-group exporter, or owner classification occurs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SixPairFiveCycleUniversalPolynomial
open BinarySixPointFiveCyclePolynomial

theorem column2 (q : Equiv.Perm (Fin 6)) (hq : q 5≠5) (x : Fin 6) :
    actualOperator representation SixPointFiveCyclePrimitive.cycle q (Pi.single 2 1) x=
      operator 0 (Pi.single 2 1) x := by
  revert q x
  decide +kernel

end SymmetricSubgroupAsymptotics.SixPairFiveCycleUniversalPolynomial

end

end

section

/-! Small selected finite polynomial check: basis column 3, six output
coordinates, and the720 actual permutations of six points. No subgroups,
normal census, generated-group exporter, or owner classification occurs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SixPairFiveCycleUniversalPolynomial
open BinarySixPointFiveCyclePolynomial

theorem column3 (q : Equiv.Perm (Fin 6)) (hq : q 5≠5) (x : Fin 6) :
    actualOperator representation SixPointFiveCyclePrimitive.cycle q (Pi.single 3 1) x=
      operator 0 (Pi.single 3 1) x := by
  revert q x
  decide +kernel

end SymmetricSubgroupAsymptotics.SixPairFiveCycleUniversalPolynomial

end

end

section

/-! Small selected finite polynomial check: basis column 4, six output
coordinates, and the720 actual permutations of six points. No subgroups,
normal census, generated-group exporter, or owner classification occurs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SixPairFiveCycleUniversalPolynomial
open BinarySixPointFiveCyclePolynomial

theorem column4 (q : Equiv.Perm (Fin 6)) (hq : q 5≠5) (x : Fin 6) :
    actualOperator representation SixPointFiveCyclePrimitive.cycle q (Pi.single 4 1) x=
      operator 0 (Pi.single 4 1) x := by
  revert q x
  decide +kernel

end SymmetricSubgroupAsymptotics.SixPairFiveCycleUniversalPolynomial

end

end

section

/-! Small selected finite polynomial check: basis column 5, six output
coordinates, and the720 actual permutations of six points. No subgroups,
normal census, generated-group exporter, or owner classification occurs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SixPairFiveCycleUniversalPolynomial
open BinarySixPointFiveCyclePolynomial

theorem column5 (q : Equiv.Perm (Fin 6)) (hq : q 5≠5) (x : Fin 6) :
    actualOperator representation SixPointFiveCyclePrimitive.cycle q (Pi.single 5 1) x=
      operator 0 (Pi.single 5 1) x := by
  revert q x
  decide +kernel

end SymmetricSubgroupAsymptotics.SixPairFiveCycleUniversalPolynomial

end

end
