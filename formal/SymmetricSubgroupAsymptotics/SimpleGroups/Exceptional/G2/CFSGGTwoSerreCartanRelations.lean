module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.G2.CFSGGTwoSerreMatrices
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDSerreRepresentation
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Lie.OfAssociative

@[expose] public section

/-! Four folded generator relations, evaluated in the original D4 matrices.
In particular the Cartan table is G₂ itself, not its transpose. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SymmetricSubgroupAsymptotics.CFSGGTwoSerreMatrices
variable (R : Type*) [CommRing R]

@[simp] theorem negative_zero : negative R 0=
    CFSGOrthogonalDSerreMatrices.negative R 4 0+
      CFSGOrthogonalDSerreMatrices.negative R 4 2+
        CFSGOrthogonalDSerreMatrices.negative R 4 3 := by
  simp only [negative,positive_zero,outerPositive,Matrix.transpose_add,
    CFSGOrthogonalDSerreMatrices.negative]

@[simp] theorem negative_one : negative R 1=
    CFSGOrthogonalDSerreMatrices.negative R 4 1 := by
  simp only [negative,positive_one,CFSGOrthogonalDSerreMatrices.negative]

 theorem EF (i j : Fin 2) :
    ⁅positive R i,negative R j⁆=if i=j then cartan R i else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [positive,outerPositive,negative_zero,negative_one,cartan,
      add_lie,lie_add,CFSGOrthogonalDSerreMatrices.EF R 4 (by decide)]

 theorem cartan_cartan (i j : Fin 2) : ⁅cartan R i,cartan R j⁆=0 := by
  fin_cases i <;> fin_cases j <;>
    simp [cartan,add_lie,lie_add,
      CFSGOrthogonalDSerreMatrices.cartan_cartan R 4 (by decide)]

 theorem HE (i j : Fin 2) :
    ⁅cartan R i,positive R j⁆=CartanMatrix.G₂ i j • positive R j := by
  fin_cases i <;> fin_cases j
  all_goals
    norm_num [cartan,positive,CartanMatrix.G₂]
    simp only [outerPositive,add_lie,lie_add,
      CFSGOrthogonalDSerreMatrices.HE R 4 (by decide)]
    norm_num [CartanMatrix.D,smul_add,neg_one_smul,neg_neg,zero_add,zsmul_eq_mul] <;>
      (first | noncomm_ring | abel)

 theorem HF (i j : Fin 2) :
    ⁅cartan R i,negative R j⁆= -(CartanMatrix.G₂ i j • negative R j) := by
  fin_cases i <;> fin_cases j
  all_goals
    norm_num [cartan,negative_zero,negative_one,CartanMatrix.G₂]
    simp only [add_lie,lie_add,CFSGOrthogonalDSerreMatrices.HF R 4 (by decide)]
    norm_num [CartanMatrix.D,smul_add,neg_one_smul,neg_neg,zero_add,zsmul_eq_mul] <;>
      (first | noncomm_ring | abel)

end SymmetricSubgroupAsymptotics.CFSGGTwoSerreMatrices
