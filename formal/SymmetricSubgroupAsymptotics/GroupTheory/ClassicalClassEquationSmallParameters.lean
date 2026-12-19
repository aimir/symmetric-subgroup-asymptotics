module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGConjugacyMinimumIndexBound
public import SymmetricSubgroupAsymptotics.GroupTheory.ComponentOrderCubeWreathNumerics
public import SymmetricSubgroupAsymptotics.GroupTheory.NonabelianSimpleProperIndex
public import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleRawONanScott
public import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleSubnormalClassBound
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGSimpleIndexTransport
public import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleRawChart
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.B.CFSGOrthogonalBBilinearOrderUpper
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.B.CFSGOrthogonalBSimpleIndexBounds
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.B.CFSGOrthogonalBilinearOrderUpper
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDIndexSquare
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDProperIndexOrderBudget
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.TwistedD.CFSGTwistedDIndexSquare
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.TwistedD.CFSGTwistedDProperIndexOrderBudget
public import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.CFSGUnitaryAdmissibleIndexSquare
public import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.CFSGUnitaryIsometryOrderUpper
public import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.CFSGUnitaryProperIndexOuterUpper

@[expose] public section

/-! Small arithmetic applications of the shared class-equation test.
Prime field orders force extension degree one from the literal
prime-power equation; the displayed integer inequalities are checked by
the kernel. This is not a subgroup or action census. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SymmetricSubgroupAsymptotics.ClassicalClassEquationCapacity

theorem exponent_eq_one_of_prime_order (q : CFSG.PrimePower)
    (hp : Nat.Prime q.order) : q.exponent = 1 :=
  (Nat.Prime.pow_inj' q.prime_isPrime hp q.exponent_pos.ne'
    (by decide : (1 : ℕ) ≠ 0)
    (show q.prime^q.exponent = q.order^1 from by rw [pow_one]; rfl)).2

end SymmetricSubgroupAsymptotics.ClassicalClassEquationCapacity
