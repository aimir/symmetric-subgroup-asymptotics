import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Serre.CFSGSerreIntegralLieAlgebra
import SymmetricSubgroupAsymptotics.SimpleGroups.CFSGSerreSquareZeroMatrixOperators
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.IntegerMatrixLieBaseChange

/-! Genuine Lie homomorphisms for the SAME original square-zero Data
integral lattice and its literal field tensor realization. Bracket
preservation follows from Data.rational and the injective integer cast;
it is not an additional Data field or a faithfulness assumption. -/
set_option autoImplicit false
noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing
namespace SymmetricSubgroupAsymptotics.CFSGSerreSquareZeroLieRealization
open CFSG.Models.Chevalley CFSGSerreIntegralLieAlgebra
open CFSGSerreSquareZeroMatrix
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
  {I : Type*} [Fintype I] [DecidableEq I] (D : Data A I)

theorem integralRepresentation_map_lie (x y : integralLattice A) :
    integralRepresentation D ⁅x, y⁆ = ⁅integralRepresentation D x, integralRepresentation D y⁆ := by
  apply integerCast_injective I
  rw [integralRepresentation_cast]
  change D.rational ⁅x.val, y.val⁆ =
    (Int.castRingHom ℚ).mapMatrix ⁅integralRepresentation D x, integralRepresentation D y⁆
  have hx := integralRepresentation_cast D x
  have hy := integralRepresentation_cast D y
  change (Int.castRingHom ℚ).mapMatrix (integralRepresentation D x) = D.rational x.val at hx
  change (Int.castRingHom ℚ).mapMatrix (integralRepresentation D y) = D.rational y.val at hy
  rw [D.rational.map_lie, IntegerMatrixLieBaseChange.mapMatrix_lie, hx, hy]

def integralLieHom : integralLattice A →ₗ⁅ℤ⁆ Matrix I I ℤ where
  toLinearMap := integralRepresentation D
  map_lie' {x y} := integralRepresentation_map_lie D x y

theorem baseChange_map_lie (K : Type) [Field K] (x y : Space A K) :
    baseChange D K ⁅x, y⁆ = ⁅baseChange D K x, baseChange D K y⁆ :=
  IntegerMatrixLieBaseChange.realization_map_lie (integralLieHom D) K x y

def baseChangeLieHom (K : Type) [Field K] : Space A K →ₗ⁅K⁆ Matrix I I K where
  toLinearMap := baseChange D K
  map_lie' {x y} := baseChange_map_lie D K x y

@[simp] theorem baseChangeLieHom_apply (K : Type) [Field K] (x : Space A K) :
    baseChangeLieHom D K x = baseChange D K x := rfl

end SymmetricSubgroupAsymptotics.CFSGSerreSquareZeroLieRealization
