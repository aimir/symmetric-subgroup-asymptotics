import SymmetricSubgroupAsymptotics.Binary.Four.BinaryFourSymmetricBlockActions

/-! The reflection extension acts on the actual sixteen points through
the same reversible chart as the four-block translation module. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace BinaryFourSymmetricBlockActions

open BinaryFourBlockAugmentation BinaryFourFullBlockCoordinates SemidirectProduct

def localReflection : Local ≃ₗ[Scalar] Local where
  toFun x := ![x 1, x 0]
  invFun x := ![x 1, x 0]
  left_inv := by intro x; ext i; fin_cases i <;> rfl
  right_inv := by intro x; ext i; fin_cases i <;> rfl
  map_add' := by intro x y; ext i; fin_cases i <;> rfl
  map_smul' := by intro a x; ext i; fin_cases i <;> rfl

def sPerm : Equiv.Perm (Fin 16) :=
  pointEquiv.permCongr ((Equiv.swap 2 3).prodCongr localReflection.toEquiv)

theorem sPerm_square : sPerm ^ 2 = 1 := by
  apply Equiv.ext
  intro i
  revert i
  decide +kernel

def binaryPermutation : Binary →* Equiv.Perm (Fin 16) :=
  powersHom 2 sPerm sPerm_square

end BinaryFourSymmetricBlockActions
end SymmetricSubgroupAsymptotics

end
