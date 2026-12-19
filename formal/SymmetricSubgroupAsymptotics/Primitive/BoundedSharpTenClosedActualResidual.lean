import SymmetricSubgroupAsymptotics.Primitive.BoundedSharpEightClosedActualResidual
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveNineOrdinaryGeneratorsWithoutClassification

/-! Preserve the strongest original primitive/block sporadic witnesses
while eliminating the independent global10 failure by its proved theorem.
All previous actual affine8/16 and Tits closures remain inherited. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedSharpTenClosedActualResidual
open TraceySharpHalfDegreeNumerics
variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))

def ActualResidual : Prop :=
  BoundedSharpTitsCompleteActualResidual.PrimitiveSporadicResidual J ∨
    BoundedSharpTitsCompleteActualResidual.OriginalNonaffineSporadicResidual J

end SymmetricSubgroupAsymptotics.BoundedSharpTenClosedActualResidual
