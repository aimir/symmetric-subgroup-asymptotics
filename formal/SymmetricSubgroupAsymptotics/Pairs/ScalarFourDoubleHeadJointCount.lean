module

public import SymmetricSubgroupAsymptotics.GroupTheory.ScalarFourHeadCount

@[expose] public section

/-! Actual index-three targets with two invariant binary coordinates and
two scalar-F4 coordinates. Missing central coordinates may be zero. The
joint coordinate map must be injective on the actual top kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics

structure ScalarFourDoubleHeadJointData (Q : Type) [Group Q] where
  headed : ScalarFourHeadedQuotient Q
  first : Fin (headed.layers + 1)
  second : Fin (headed.layers + 1)
  invariant : Fin 2 → (headed.top.ker →* Multiplicative (ZMod 2))
  invariant_conj : ∀ q p j,
    invariant j (MulAut.conjNormal q p) = invariant j p
  joint : Function.Injective (fun p : headed.top.ker =>
    ((invariant 0 p, invariant 1 p),
      (headed.coord first p, headed.coord second p)))

end SymmetricSubgroupAsymptotics
end
