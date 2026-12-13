import SymmetricSubgroupAsymptotics.Binary.BinaryCoordinateBasisChecks
import SymmetricSubgroupAsymptotics.Binary.BinaryCoordinateRegistry
import SymmetricSubgroupAsymptotics.GroupTheory.LiteralPolynomialSpanWitness
import SymmetricSubgroupAsymptotics.GroupTheory.DerivedGeneratorWords
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelvePairFiniteCatalogueRowsTo
import Mathlib.Algebra.Algebra.Tower
import SymmetricSubgroupAsymptotics.Binary.BinaryLocalAlternatingFourPolynomial
section

/-! Exact row5 coordinates and acting matrix units. The ternary average
splits four block constants from eight augmentation coordinates. On the
augmentation, a corrected reflection and the ternary translation give
two-by-two matrix units; the square of the original four-cycle acts on
each four-dimensional row as two transpositions. All certificates check
displayed basis vectors and retain the original three permutations. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical MonoidAlgebra Polynomial

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwelveRow5NaturalCoordinates

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue

abbrev Top := Row5Top
abbrev Vector := Fin 12 → ZMod 2

def generators : Fin 3 → Top := closureGenerators row5Generators
theorem generators_full : Subgroup.closure (Set.range generators) = ⊤ :=
  closureGenerators_full row5Generators

def t : Top := generators 0
def s : Top := generators 2
def representation : Representation (ZMod 2) Top Vector :=
  permutationFunctionRepresentation (ZMod 2) Top (Fin 12)

def constantBasis : Fin 4 → ℕ := ![273, 546, 1092, 2184]
def augmentationBasis : Fin 8 → ℕ := ![2962, 1198, 3808, 2107, 697, 3658, 238, 2947]
def augmentationDual : Fin 8 → ℕ := ![427, 2758, 1768, 2587, 2737, 3178, 3718, 442]

def constantChart : BinaryCoordinateSpace 12 4 :=
  binaryCoordinateSpaceOfBasisMasks 12 4 constantBasis constantBasis (by
    intro i; funext j; revert i j; decide +kernel)

def augmentationChart : BinaryCoordinateSpace 12 8 :=
  binaryCoordinateSpaceOfBasisMasks 12 8 augmentationBasis augmentationDual (by
    intro i; funext j; revert i j; decide +kernel)

private theorem constant_positive : ∀ q j x,
    constantChart.inclusion (constantChart.coordinates
      (representation (generators q) (constantChart.inclusion (Pi.single j 1)))) x =
      representation (generators q) (constantChart.inclusion (Pi.single j 1)) x := by
  decide +kernel

private theorem constant_negative : ∀ q j x,
    constantChart.inclusion (constantChart.coordinates
      (representation (generators q)⁻¹ (constantChart.inclusion (Pi.single j 1)))) x =
      representation (generators q)⁻¹ (constantChart.inclusion (Pi.single j 1)) x := by
  decide +kernel

private theorem augmentation_positive : ∀ q j x,
    augmentationChart.inclusion (augmentationChart.coordinates
      (representation (generators q) (augmentationChart.inclusion (Pi.single j 1)))) x =
      representation (generators q) (augmentationChart.inclusion (Pi.single j 1)) x := by
  decide +kernel

private theorem augmentation_negative : ∀ q j x,
    augmentationChart.inclusion (augmentationChart.coordinates
      (representation (generators q)⁻¹ (augmentationChart.inclusion (Pi.single j 1)))) x =
      representation (generators q)⁻¹ (augmentationChart.inclusion (Pi.single j 1)) x := by
  decide +kernel

def constants : Subrepresentation representation :=
  constantChart.subrepresentationOfGenerators representation generators generators_full
    (fun q j ↦ (constantChart.mem_iff _).mpr (funext (constant_positive q j)))
    (fun q j ↦ (constantChart.mem_iff _).mpr (funext (constant_negative q j)))

def augmentation : Subrepresentation representation :=
  augmentationChart.subrepresentationOfGenerators representation generators generators_full
    (fun q j ↦ (augmentationChart.mem_iff _).mpr (funext (augmentation_positive q j)))
    (fun q j ↦ (augmentationChart.mem_iff _).mpr (funext (augmentation_negative q j)))

def rectangleIndex : Fin 2 × Fin 4 ≃ Fin 8 := finProdFinEquiv

def rectangularCoordinates :
    (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → Fin 4 → ZMod 2) where
  toFun v i j := v (rectangleIndex (i, j))
  invFun v q := v (rectangleIndex.symm q).1 (rectangleIndex.symm q).2
  left_inv v := by funext q; exact congrArg v (rectangleIndex.apply_symm_apply q)
  right_inv v := by
    funext i j
    change v (rectangleIndex.symm (rectangleIndex (i, j))).1
      (rectangleIndex.symm (rectangleIndex (i, j))).2 = v i j
    rw [rectangleIndex.symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def constantOperator : Module.End (ZMod 2) (Fin 4 → ZMod 2) :=
  LinearMap.pi (fun i ↦ LinearMap.proj (![1, 2, 3, 0] i : Fin 4))

def fibreOperator : Module.End (ZMod 2) (Fin 4 → ZMod 2) :=
  LinearMap.pi (fun i ↦ LinearMap.proj (![1, 0, 3, 2] i : Fin 4))

def constantWitness : LiteralPolynomialSpanWitness constantOperator 1 3 where
  vectors _ m := Pi.single (![0, 3, 2, 1] m : Fin 4) 1
  step := by intro j m; funext x; revert j m x; decide +kernel
  selected i := (0, ![0, 3, 2, 1] i)
  coefficient i := Pi.single i 1
  point_eq := by decide +kernel

def fibreWitness : LiteralPolynomialSpanWitness fibreOperator 2 1 where
  vectors j m := Pi.single (![![0, 1], ![2, 3]] j m : Fin 4) 1
  step := by intro j m; funext x; revert j m x; decide +kernel
  selected := ![(0, 0), (0, 1), (1, 0), (1, 1)]
  coefficient i := Pi.single i 1
  point_eq := by decide +kernel

def matrixCoordinates (i j : Fin 2) : Module.End (ZMod 2) (Fin 8 → ZMod 2) :=
  rectangularCoordinates.symm.toLinearMap.comp
    ((LinearMap.single (ZMod 2) (fun _ : Fin 2 ↦ Fin 4 → ZMod 2) i).comp
      ((LinearMap.proj j).comp rectangularCoordinates.toLinearMap))

def fibreCoordinates : Module.End (ZMod 2) (Fin 8 → ZMod 2) :=
  rectangularCoordinates.symm.toLinearMap.comp
    (LinearMap.pi fun i : Fin 2 ↦ fibreOperator.comp
      ((LinearMap.proj i).comp rectangularCoordinates.toLinearMap))

def correctedReflectionOperator : Module.End (ZMod 2) Vector :=
  (1 + representation t * (1 + representation s ^ 2)) * representation s

def firstProjectionOperator : Module.End (ZMod 2) Vector :=
  (1 + correctedReflectionOperator) * representation t

def matrixOperator (i j : Fin 2) : Module.End (ZMod 2) Vector :=
  ![![firstProjectionOperator,
      firstProjectionOperator * representation t * (1 + firstProjectionOperator)],
    ![(1 + firstProjectionOperator) * representation t ^ 2 * firstProjectionOperator,
      1 + firstProjectionOperator]] i j

def correctedReflectionScalar : (ZMod 2)[Top] :=
  (1 + MonoidAlgebra.single t 1 * (1 + MonoidAlgebra.single s 1 ^ 2)) *
    MonoidAlgebra.single s 1

def firstProjectionScalar : (ZMod 2)[Top] :=
  (1 + correctedReflectionScalar) * MonoidAlgebra.single t 1

def matrixScalar (i j : Fin 2) : (ZMod 2)[Top] :=
  ![![firstProjectionScalar,
      firstProjectionScalar * MonoidAlgebra.single t 1 * (1 + firstProjectionScalar)],
    ![(1 + firstProjectionScalar) * MonoidAlgebra.single t 1 ^ 2 * firstProjectionScalar,
      1 + firstProjectionScalar]] i j

theorem matrixOperator_eq (i j : Fin 2) :
    matrixOperator i j = representation.asAlgebraHom (matrixScalar i j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [matrixOperator, matrixScalar, firstProjectionOperator, firstProjectionScalar,
      correctedReflectionOperator, correctedReflectionScalar, Matrix.cons_val_zero',
      Matrix.cons_val_succ', map_add, map_mul, map_pow, map_one,
      Representation.asAlgebraHom_single, one_smul]

private theorem constant_operator_basis : ∀ (j : Fin 4) (x : Fin 12),
    representation s (constantChart.inclusion (Pi.single j 1)) x =
      constantChart.inclusion (constantOperator (Pi.single j 1)) x := by decide +kernel

theorem constant_operator (v : Fin 4 → ZMod 2) :
    representation s (constantChart.inclusion v) = constantChart.inclusion (constantOperator v) := by
  have hm : (representation s).comp constantChart.inclusion =
      constantChart.inclusion.comp constantOperator := by
    apply (Pi.basisFun (ZMod 2) (Fin 4)).ext
    intro j
    rw [Pi.basisFun_apply]
    exact funext (constant_operator_basis j)
  exact LinearMap.congr_fun hm v

private theorem matrix_basis : ∀ (i j : Fin 2) (q : Fin 8) (x : Fin 12),
    matrixOperator i j (augmentationChart.inclusion (Pi.single q 1)) x =
      augmentationChart.inclusion (matrixCoordinates i j (Pi.single q 1)) x := by
  decide +kernel

theorem matrix_action (i j : Fin 2) (v : Fin 8 → ZMod 2) :
    matrixOperator i j (augmentationChart.inclusion v) =
      augmentationChart.inclusion (matrixCoordinates i j v) := by
  have hm : (matrixOperator i j).comp augmentationChart.inclusion =
      augmentationChart.inclusion.comp (matrixCoordinates i j) := by
    apply (Pi.basisFun (ZMod 2) (Fin 8)).ext
    intro q
    rw [Pi.basisFun_apply]
    exact funext (matrix_basis i j q)
  exact LinearMap.congr_fun hm v

private theorem fibre_basis : ∀ (q : Fin 8) (x : Fin 12),
    (representation s ^ 2) (augmentationChart.inclusion (Pi.single q 1)) x =
      augmentationChart.inclusion (fibreCoordinates (Pi.single q 1)) x := by decide +kernel

theorem fibre_action (v : Fin 8 → ZMod 2) :
    (representation s ^ 2) (augmentationChart.inclusion v) =
      augmentationChart.inclusion (fibreCoordinates v) := by
  have hm : (representation s ^ 2).comp augmentationChart.inclusion =
      augmentationChart.inclusion.comp fibreCoordinates := by
    apply (Pi.basisFun (ZMod 2) (Fin 8)).ext
    intro q
    rw [Pi.basisFun_apply]
    exact funext (fibre_basis q)
  exact LinearMap.congr_fun hm v

def projectionOperator : Module.End (ZMod 2) Vector :=
  1 + representation t + representation t ^ 2

def projectionScalar : (ZMod 2)[Top] :=
  1 + MonoidAlgebra.single t 1 + MonoidAlgebra.single t 1 ^ 2

theorem projectionOperator_eq : projectionOperator = representation.asAlgebraHom projectionScalar := by
  simp only [projectionOperator, projectionScalar, map_add, map_pow, map_one,
    Representation.asAlgebraHom_single, one_smul]

private theorem projection_constant_basis : ∀ (j : Fin 4) (x : Fin 12),
    projectionOperator (constantChart.inclusion (Pi.single j 1)) x =
      constantChart.inclusion (Pi.single j 1) x := by decide +kernel

private theorem projection_augmentation_basis : ∀ (j : Fin 8) (x : Fin 12),
    projectionOperator (augmentationChart.inclusion (Pi.single j 1)) x = 0 := by decide +kernel

theorem projection_constant (v : Fin 4 → ZMod 2) :
    projectionOperator (constantChart.inclusion v) = constantChart.inclusion v := by
  have hm : projectionOperator.comp constantChart.inclusion = constantChart.inclusion := by
    apply (Pi.basisFun (ZMod 2) (Fin 4)).ext
    intro j
    rw [Pi.basisFun_apply]
    exact funext (projection_constant_basis j)
  exact LinearMap.congr_fun hm v

theorem projection_augmentation (v : Fin 8 → ZMod 2) :
    projectionOperator (augmentationChart.inclusion v) = 0 := by
  have hm : projectionOperator.comp augmentationChart.inclusion = 0 := by
    apply (Pi.basisFun (ZMod 2) (Fin 8)).ext
    intro j
    rw [Pi.basisFun_apply]
    exact funext (projection_augmentation_basis j)
  exact LinearMap.congr_fun hm v

private theorem decomposition_basis : ∀ (i x : Fin 12),
    (constantChart.inclusion.comp constantChart.coordinates +
      augmentationChart.inclusion.comp augmentationChart.coordinates)
        (Pi.single i 1) x = (Pi.single i 1 : Vector) x := by decide +kernel

theorem decomposition (v : Vector) :
    constantChart.inclusion (constantChart.coordinates v) +
      augmentationChart.inclusion (augmentationChart.coordinates v) = v := by
  have hm : constantChart.inclusion.comp constantChart.coordinates +
      augmentationChart.inclusion.comp augmentationChart.coordinates = LinearMap.id := by
    apply (Pi.basisFun (ZMod 2) (Fin 12)).ext
    intro i
    rw [Pi.basisFun_apply]
    exact funext (decomposition_basis i)
  exact LinearMap.congr_fun hm v

end PrimitiveAffineDegreeTwoTwelveRow5NaturalCoordinates
end SymmetricSubgroupAsymptotics

end

end

section

/-!
# Literal coordinates and algebra operators for joint row 17

The ternary blocks, in cyclic order, are (3,7,11), (6,10,2),
(9,1,5), (0,4,8). On their two-dimensional augmentations write
R(a,b)=(a+b,a) and F(a,b)=(b,a). The two four-dimensional copies are
(a,b,Fa,Fb) and its global R-multiple. The eight columns below retain
these copies in alternating column order.

For the original generators g,s, put P=g+g² and Q=P(g+s²)P.
The sixteen elements s^i Q s^-j act as row matrix units on the two
copies. The actual algebra element (1+g+g²)(1+h+h²), h=sgs^-1,
projects onto the four block-constant coordinates. All finite checks
below concern displayed basis vectors and individual points only.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical MonoidAlgebra

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwelveRow17NaturalCoordinates

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue

abbrev Top := Row17Top
abbrev Vector := Fin 12 → ZMod 2
abbrev Rect := Fin 4 → Fin 2 → ZMod 2

def generators : Fin 2 → Top := closureGenerators row17Generators

theorem generators_full : Subgroup.closure (Set.range generators) = ⊤ :=
  closureGenerators_full row17Generators

def g : Top := generators 0
def s : Top := generators 1
def h : Top := s * g * s⁻¹

def representation : Representation (ZMod 2) Top Vector :=
  permutationFunctionRepresentation (ZMod 2) Top (Fin 12)

def constantBasis : Fin 4 → ℕ := ![2184, 1092, 546, 273]
def augmentationBasis : Fin 8 → ℕ :=
  ![2090, 680, 340, 1345, 2720, 2570, 1285, 85]
def augmentationDual : Fin 8 → ℕ :=
  ![2570, 2720, 85, 1285, 680, 2090, 1345, 340]

def constantChart : BinaryCoordinateSpace 12 4 :=
  binaryCoordinateSpaceOfBasisMasks 12 4 constantBasis constantBasis (by
    intro i
    funext j
    revert i j
    decide +kernel)

def augmentationChart : BinaryCoordinateSpace 12 8 :=
  binaryCoordinateSpaceOfBasisMasks 12 8 augmentationBasis augmentationDual (by
    intro i
    funext j
    revert i j
    decide +kernel)

private theorem constant_positive : ∀ q j x,
    constantChart.inclusion (constantChart.coordinates
      (representation (generators q) (constantChart.inclusion (Pi.single j 1)))) x =
      representation (generators q) (constantChart.inclusion (Pi.single j 1)) x := by
  decide +kernel

private theorem constant_negative : ∀ q j x,
    constantChart.inclusion (constantChart.coordinates
      (representation (generators q)⁻¹ (constantChart.inclusion (Pi.single j 1)))) x =
      representation (generators q)⁻¹ (constantChart.inclusion (Pi.single j 1)) x := by
  decide +kernel

private theorem augmentation_positive : ∀ q j x,
    augmentationChart.inclusion (augmentationChart.coordinates
      (representation (generators q) (augmentationChart.inclusion (Pi.single j 1)))) x =
      representation (generators q) (augmentationChart.inclusion (Pi.single j 1)) x := by
  decide +kernel

private theorem augmentation_negative : ∀ q j x,
    augmentationChart.inclusion (augmentationChart.coordinates
      (representation (generators q)⁻¹ (augmentationChart.inclusion (Pi.single j 1)))) x =
      representation (generators q)⁻¹ (augmentationChart.inclusion (Pi.single j 1)) x := by
  decide +kernel

def constants : Subrepresentation representation :=
  constantChart.subrepresentationOfGenerators representation generators generators_full
    (fun q j ↦ (constantChart.mem_iff _).mpr (funext (constant_positive q j)))
    (fun q j ↦ (constantChart.mem_iff _).mpr (funext (constant_negative q j)))

def augmentation : Subrepresentation representation :=
  augmentationChart.subrepresentationOfGenerators representation generators generators_full
    (fun q j ↦ (augmentationChart.mem_iff _).mpr (funext (augmentation_positive q j)))
    (fun q j ↦ (augmentationChart.mem_iff _).mpr (funext (augmentation_negative q j)))

def rectangleIndex : Fin 4 × Fin 2 ≃ Fin 8 := finProdFinEquiv

def rectangularCoordinates : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] Rect where
  toFun v i j := v (rectangleIndex (i, j))
  invFun v t := v (rectangleIndex.symm t).1 (rectangleIndex.symm t).2
  left_inv v := by
    funext t
    exact congrArg v (rectangleIndex.apply_symm_apply t)
  right_inv v := by
    funext i j
    change v (rectangleIndex.symm (rectangleIndex (i, j))).1
      (rectangleIndex.symm (rectangleIndex (i, j))).2 = v i j
    rw [rectangleIndex.symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rowUnit (i j : Fin 4) : Module.End (ZMod 2) (Fin 8 → ZMod 2) :=
  rectangularCoordinates.symm.toLinearMap.comp
    ((LinearMap.single (ZMod 2) (fun _ : Fin 4 ↦ Fin 2 → ZMod 2) i).comp
      ((LinearMap.proj j).comp rectangularCoordinates.toLinearMap))

def firstOperator : Module.End (ZMod 2) Vector :=
  representation g + representation g ^ 2

def cornerOperator : Module.End (ZMod 2) Vector :=
  firstOperator * (representation g + representation s ^ 2) * firstOperator

def unitOperator (i j : Fin 4) : Module.End (ZMod 2) Vector :=
  representation (s ^ i.val) * cornerOperator * representation ((s⁻¹) ^ j.val)

def cornerScalar : (ZMod 2)[Top] :=
  (MonoidAlgebra.single g 1 + MonoidAlgebra.single g 1 ^ 2) *
    (MonoidAlgebra.single g 1 + MonoidAlgebra.single s 1 ^ 2) *
    (MonoidAlgebra.single g 1 + MonoidAlgebra.single g 1 ^ 2)

def unitScalar (i j : Fin 4) : (ZMod 2)[Top] :=
  MonoidAlgebra.single (s ^ i.val) 1 * cornerScalar *
    MonoidAlgebra.single ((s⁻¹) ^ j.val) 1

theorem unitOperator_eq (i j : Fin 4) :
    unitOperator i j = representation.asAlgebraHom (unitScalar i j) := by
  simp only [unitOperator, cornerOperator, firstOperator, unitScalar, cornerScalar,
    map_mul, map_add, map_pow, Representation.asAlgebraHom_single, one_smul]

private theorem unit_basis_checked : ∀ (i j : Fin 4) (t : Fin 8) (x : Fin 12),
    unitOperator i j (augmentationChart.inclusion (Pi.single t 1)) x =
      augmentationChart.inclusion (rowUnit i j (Pi.single t 1)) x := by
  decide +kernel

theorem unit_apply (i j : Fin 4) (v : Fin 8 → ZMod 2) :
    unitOperator i j (augmentationChart.inclusion v) =
      augmentationChart.inclusion (rowUnit i j v) := by
  have hm : (unitOperator i j).comp augmentationChart.inclusion =
      augmentationChart.inclusion.comp (rowUnit i j) := by
    apply (Pi.basisFun (ZMod 2) (Fin 8)).ext
    intro t
    rw [Pi.basisFun_apply]
    exact funext (unit_basis_checked i j t)
  exact LinearMap.congr_fun hm v

def projectionOperator : Module.End (ZMod 2) Vector :=
  (1 + representation g + representation g ^ 2) *
    (1 + representation h + representation h ^ 2)

def projectionScalar : (ZMod 2)[Top] :=
  (1 + MonoidAlgebra.single g 1 + MonoidAlgebra.single g 1 ^ 2) *
    (1 + MonoidAlgebra.single h 1 + MonoidAlgebra.single h 1 ^ 2)

theorem projectionOperator_eq :
    projectionOperator = representation.asAlgebraHom projectionScalar := by
  simp only [projectionOperator, projectionScalar, map_mul, map_add, map_pow, map_one,
    Representation.asAlgebraHom_single, one_smul]

private theorem projection_constant_basis : ∀ (i : Fin 4) (x : Fin 12),
    projectionOperator (constantChart.inclusion (Pi.single i 1)) x =
      constantChart.inclusion (Pi.single i 1) x := by
  decide +kernel

private theorem projection_augmentation_basis : ∀ (i : Fin 8) (x : Fin 12),
    projectionOperator (augmentationChart.inclusion (Pi.single i 1)) x = 0 := by
  decide +kernel

theorem projection_constant (v : Fin 4 → ZMod 2) :
    projectionOperator (constantChart.inclusion v) = constantChart.inclusion v := by
  have hm : projectionOperator.comp constantChart.inclusion = constantChart.inclusion := by
    apply (Pi.basisFun (ZMod 2) (Fin 4)).ext
    intro i
    rw [Pi.basisFun_apply]
    exact funext (projection_constant_basis i)
  exact LinearMap.congr_fun hm v

theorem projection_augmentation (v : Fin 8 → ZMod 2) :
    projectionOperator (augmentationChart.inclusion v) = 0 := by
  have hm : projectionOperator.comp augmentationChart.inclusion = 0 := by
    apply (Pi.basisFun (ZMod 2) (Fin 8)).ext
    intro i
    rw [Pi.basisFun_apply]
    exact funext (projection_augmentation_basis i)
  exact LinearMap.congr_fun hm v

private theorem decomposition_basis : ∀ (i x : Fin 12),
    (constantChart.inclusion.comp constantChart.coordinates +
      augmentationChart.inclusion.comp augmentationChart.coordinates)
        (Pi.single i 1) x = (Pi.single i 1 : Vector) x := by
  decide +kernel

theorem decomposition (v : Vector) :
    constantChart.inclusion (constantChart.coordinates v) +
      augmentationChart.inclusion (augmentationChart.coordinates v) = v := by
  have hm : constantChart.inclusion.comp constantChart.coordinates +
      augmentationChart.inclusion.comp augmentationChart.coordinates = LinearMap.id := by
    apply (Pi.basisFun (ZMod 2) (Fin 12)).ext
    intro i
    rw [Pi.basisFun_apply]
    exact funext (decomposition_basis i)
  exact LinearMap.congr_fun hm v

private theorem constant_orbit_basis : ∀ (i : Fin 4) (x : Fin 12),
    representation (s ^ i.val) (constantChart.inclusion (Pi.single 0 1)) x =
      constantChart.inclusion (Pi.single i 1) x := by
  decide +kernel

theorem constant_orbit (i : Fin 4) :
    representation (s ^ i.val) (constantChart.inclusion (Pi.single 0 1)) =
      constantChart.inclusion (Pi.single i 1) :=
  funext (constant_orbit_basis i)

end PrimitiveAffineDegreeTwoTwelveRow17NaturalCoordinates
end SymmetricSubgroupAsymptotics

end

end

section

/-! Exact row20 coordinates. The chart (u,v) ↦ 3u+4v modulo12 makes
the first two generators act on four positions and the third on three
positions. The central ternary projector separates four constant and
eight augmentation coordinates. All certificates check basis vectors. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical MonoidAlgebra

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwelveRow20NaturalCoordinates

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue

abbrev Top := Row20Top
abbrev Vector := Fin 12 → ZMod 2
abbrev Scalar := BinaryQuadraticField.Scalar

def generators : Fin 3 → Top := closureGenerators row20Generators
theorem generators_full : Subgroup.closure (Set.range generators) = ⊤ :=
  closureGenerators_full row20Generators

def a : Top := generators 0
def b : Top := generators 1
def c : Top := generators 2
def representation : Representation (ZMod 2) Top Vector :=
  permutationFunctionRepresentation (ZMod 2) Top (Fin 12)

def constantBasis : Fin 4 → ℕ := ![273, 2184, 1092, 546]
def augmentationBasis : Fin 8 → ℕ := ![257, 272, 2056, 2176, 68, 1028, 544, 34]
def augmentationDual : Fin 8 → ℕ := ![272, 257, 2176, 2056, 1028, 68, 34, 544]

def constantChart : BinaryCoordinateSpace 12 4 :=
  binaryCoordinateSpaceOfBasisMasks 12 4 constantBasis constantBasis (by
    intro i
    funext j
    revert i j
    decide +kernel)

def augmentationChart : BinaryCoordinateSpace 12 8 :=
  binaryCoordinateSpaceOfBasisMasks 12 8 augmentationBasis augmentationDual (by
    intro i
    funext j
    revert i j
    decide +kernel)

private theorem constant_positive : ∀ q j x,
    constantChart.inclusion (constantChart.coordinates
      (representation (generators q) (constantChart.inclusion (Pi.single j 1)))) x =
      representation (generators q) (constantChart.inclusion (Pi.single j 1)) x := by
  decide +kernel

private theorem constant_negative : ∀ q j x,
    constantChart.inclusion (constantChart.coordinates
      (representation (generators q)⁻¹ (constantChart.inclusion (Pi.single j 1)))) x =
      representation (generators q)⁻¹ (constantChart.inclusion (Pi.single j 1)) x := by
  decide +kernel

private theorem augmentation_positive : ∀ q j x,
    augmentationChart.inclusion (augmentationChart.coordinates
      (representation (generators q) (augmentationChart.inclusion (Pi.single j 1)))) x =
      representation (generators q) (augmentationChart.inclusion (Pi.single j 1)) x := by
  decide +kernel

private theorem augmentation_negative : ∀ q j x,
    augmentationChart.inclusion (augmentationChart.coordinates
      (representation (generators q)⁻¹ (augmentationChart.inclusion (Pi.single j 1)))) x =
      representation (generators q)⁻¹ (augmentationChart.inclusion (Pi.single j 1)) x := by
  decide +kernel

def constants : Subrepresentation representation :=
  constantChart.subrepresentationOfGenerators representation generators generators_full
    (fun q j ↦ (constantChart.mem_iff _).mpr (funext (constant_positive q j)))
    (fun q j ↦ (constantChart.mem_iff _).mpr (funext (constant_negative q j)))

def augmentation : Subrepresentation representation :=
  augmentationChart.subrepresentationOfGenerators representation generators generators_full
    (fun q j ↦ (augmentationChart.mem_iff _).mpr (funext (augmentation_positive q j)))
    (fun q j ↦ (augmentationChart.mem_iff _).mpr (funext (augmentation_negative q j)))

def rectangleIndex : Fin 4 × Fin 2 ≃ Fin 8 := finProdFinEquiv

def rectangularCoordinates :
    (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → Fin 2 → ZMod 2) where
  toFun v i j := v (rectangleIndex (i, j))
  invFun v t := v (rectangleIndex.symm t).1 (rectangleIndex.symm t).2
  left_inv v := by
    funext t
    exact congrArg v (rectangleIndex.apply_symm_apply t)
  right_inv v := by
    funext i j
    change v (rectangleIndex.symm (rectangleIndex (i, j))).1
      (rectangleIndex.symm (rectangleIndex (i, j))).2 = v i j
    rw [rectangleIndex.symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fieldCoordinates : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → Scalar) :=
  rectangularCoordinates.trans (LinearEquiv.piCongrRight fun _ : Fin 4 ↦
    (QuadraticAlgebra.linearEquivTuple (1 : ZMod 2) 1).symm)

def coordinateOperator : Module.End (ZMod 2) (Fin 8 → ZMod 2) :=
  fieldCoordinates.symm.toLinearMap.comp
    (((BinaryLocalAlternatingFourPolynomial.operator Scalar).restrictScalars (ZMod 2)).comp
      fieldCoordinates.toLinearMap)

def omegaOperator : Module.End (ZMod 2) (Fin 8 → ZMod 2) :=
  fieldCoordinates.symm.toLinearMap.comp
    ((Algebra.lsmul (ZMod 2) (ZMod 2) (Fin 4 → Scalar) BinaryQuadraticField.omega).comp
      fieldCoordinates.toLinearMap)

def averageOperator : Module.End (ZMod 2) Vector :=
  1 + representation a + representation a ^ 2

def operator : Module.End (ZMod 2) Vector :=
  averageOperator * representation (a * b) * averageOperator + 1 + representation a ^ 2

def averageScalar : (ZMod 2)[Top] :=
  1 + MonoidAlgebra.single a 1 + MonoidAlgebra.single a 1 ^ 2

def operatorScalar : (ZMod 2)[Top] :=
  averageScalar * MonoidAlgebra.single (a * b) 1 * averageScalar + 1 +
    MonoidAlgebra.single a 1 ^ 2

theorem operator_eq : operator = representation.asAlgebraHom operatorScalar := by
  simp only [operator, averageOperator, operatorScalar, averageScalar, map_mul, map_add,
    map_pow, map_one, Representation.asAlgebraHom_single, one_smul]

private theorem constant_operator_basis : ∀ (j : Fin 4) (x : Fin 12),
    operator (constantChart.inclusion (Pi.single j 1)) x =
      constantChart.inclusion
        (BinaryLocalAlternatingFourPolynomial.operator (ZMod 2) (Pi.single j 1)) x := by
  decide +kernel

private theorem augmentation_operator_basis : ∀ (j : Fin 8) (x : Fin 12),
    operator (augmentationChart.inclusion (Pi.single j 1)) x =
      augmentationChart.inclusion (coordinateOperator (Pi.single j 1)) x := by
  decide +kernel

private theorem omega_basis : ∀ (j : Fin 8) (x : Fin 12),
    representation c⁻¹ (augmentationChart.inclusion (Pi.single j 1)) x =
      augmentationChart.inclusion (omegaOperator (Pi.single j 1)) x := by
  decide +kernel

theorem constant_operator (v : Fin 4 → ZMod 2) :
    operator (constantChart.inclusion v) = constantChart.inclusion
      (BinaryLocalAlternatingFourPolynomial.operator (ZMod 2) v) := by
  have hm : operator.comp constantChart.inclusion = constantChart.inclusion.comp
      (BinaryLocalAlternatingFourPolynomial.operator (ZMod 2)) := by
    apply (Pi.basisFun (ZMod 2) (Fin 4)).ext
    intro j
    rw [Pi.basisFun_apply]
    exact funext (constant_operator_basis j)
  exact LinearMap.congr_fun hm v

theorem augmentation_operator (v : Fin 8 → ZMod 2) :
    operator (augmentationChart.inclusion v) =
      augmentationChart.inclusion (coordinateOperator v) := by
  have hm : operator.comp augmentationChart.inclusion =
      augmentationChart.inclusion.comp coordinateOperator := by
    apply (Pi.basisFun (ZMod 2) (Fin 8)).ext
    intro j
    rw [Pi.basisFun_apply]
    exact funext (augmentation_operator_basis j)
  exact LinearMap.congr_fun hm v

theorem omega_apply (v : Fin 8 → ZMod 2) :
    representation c⁻¹ (augmentationChart.inclusion v) =
      augmentationChart.inclusion (omegaOperator v) := by
  have hm : (representation c⁻¹).comp augmentationChart.inclusion =
      augmentationChart.inclusion.comp omegaOperator := by
    apply (Pi.basisFun (ZMod 2) (Fin 8)).ext
    intro j
    rw [Pi.basisFun_apply]
    exact funext (omega_basis j)
  exact LinearMap.congr_fun hm v

def projectionOperator : Module.End (ZMod 2) Vector :=
  1 + representation c + representation c ^ 2

def projectionScalar : (ZMod 2)[Top] :=
  1 + MonoidAlgebra.single c 1 + MonoidAlgebra.single c 1 ^ 2

theorem projectionOperator_eq :
    projectionOperator = representation.asAlgebraHom projectionScalar := by
  simp only [projectionOperator, projectionScalar, map_add, map_pow, map_one,
    Representation.asAlgebraHom_single, one_smul]

private theorem projection_constant_basis : ∀ (j : Fin 4) (x : Fin 12),
    projectionOperator (constantChart.inclusion (Pi.single j 1)) x =
      constantChart.inclusion (Pi.single j 1) x := by decide +kernel

private theorem projection_augmentation_basis : ∀ (j : Fin 8) (x : Fin 12),
    projectionOperator (augmentationChart.inclusion (Pi.single j 1)) x = 0 := by decide +kernel

theorem projection_constant (v : Fin 4 → ZMod 2) :
    projectionOperator (constantChart.inclusion v) = constantChart.inclusion v := by
  have hm : projectionOperator.comp constantChart.inclusion = constantChart.inclusion := by
    apply (Pi.basisFun (ZMod 2) (Fin 4)).ext
    intro j
    rw [Pi.basisFun_apply]
    exact funext (projection_constant_basis j)
  exact LinearMap.congr_fun hm v

theorem projection_augmentation (v : Fin 8 → ZMod 2) :
    projectionOperator (augmentationChart.inclusion v) = 0 := by
  have hm : projectionOperator.comp augmentationChart.inclusion = 0 := by
    apply (Pi.basisFun (ZMod 2) (Fin 8)).ext
    intro j
    rw [Pi.basisFun_apply]
    exact funext (projection_augmentation_basis j)
  exact LinearMap.congr_fun hm v

private theorem decomposition_basis : ∀ (i x : Fin 12),
    (constantChart.inclusion.comp constantChart.coordinates +
      augmentationChart.inclusion.comp augmentationChart.coordinates)
        (Pi.single i 1) x = (Pi.single i 1 : Vector) x := by decide +kernel

theorem decomposition (v : Vector) :
    constantChart.inclusion (constantChart.coordinates v) +
      augmentationChart.inclusion (augmentationChart.coordinates v) = v := by
  have hm : constantChart.inclusion.comp constantChart.coordinates +
      augmentationChart.inclusion.comp augmentationChart.coordinates = LinearMap.id := by
    apply (Pi.basisFun (ZMod 2) (Fin 12)).ext
    intro i
    rw [Pi.basisFun_apply]
    exact funext (decomposition_basis i)
  exact LinearMap.congr_fun hm v

end PrimitiveAffineDegreeTwoTwelveRow20NaturalCoordinates
end SymmetricSubgroupAsymptotics

end

end

section

/-! Exact coordinates for the augmentation-translation/A4 root action.
The original generators are t=(1,1,1,0), s=(012), a=(123), on four
centered ternary blocks. Two ternary norms separate block constants from
augmentation, and their difference isolates the last augmentation fibre.
Pure block permutations transport this fibre to give actual matrix units.
All finite certificates test displayed basis vectors only. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical MonoidAlgebra

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwelveRow133NaturalCoordinates

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue

abbrev Top := Row133Top
abbrev Vector := Fin 12 → ZMod 2

def generators : Fin 3 → Top := closureGenerators row133Generators
theorem generators_full : Subgroup.closure (Set.range generators) = ⊤ :=
  closureGenerators_full row133Generators

def t : Top := generators 0
def s : Top := generators 1
def a : Top := generators 2
def u : Top := a * t * a⁻¹
def d : Top := a ^ 2 * s * a ^ 2
def transport : Fin 4 → Top := ![s ^ 2 * a, a, s * a, 1]

def representation : Representation (ZMod 2) Top Vector :=
  permutationFunctionRepresentation (ZMod 2) Top (Fin 12)

def constantBasis : Fin 4 → ℕ := ![2184, 1092, 546, 273]
def augmentationBasis : Fin 8 → ℕ := ![2176, 136, 1028, 1088, 34, 514, 272, 17]
def augmentationDual : Fin 8 → ℕ := ![136, 2176, 1088, 1028, 514, 34, 17, 272]

def constantChart : BinaryCoordinateSpace 12 4 :=
  binaryCoordinateSpaceOfBasisMasks 12 4 constantBasis constantBasis (by
    intro i; funext j; revert i j; decide +kernel)

def augmentationChart : BinaryCoordinateSpace 12 8 :=
  binaryCoordinateSpaceOfBasisMasks 12 8 augmentationBasis augmentationDual (by
    intro i; funext j; revert i j; decide +kernel)

private theorem constant_positive : ∀ q j x,
    constantChart.inclusion (constantChart.coordinates
      (representation (generators q) (constantChart.inclusion (Pi.single j 1)))) x =
      representation (generators q) (constantChart.inclusion (Pi.single j 1)) x := by
  decide +kernel

private theorem constant_negative : ∀ q j x,
    constantChart.inclusion (constantChart.coordinates
      (representation (generators q)⁻¹ (constantChart.inclusion (Pi.single j 1)))) x =
      representation (generators q)⁻¹ (constantChart.inclusion (Pi.single j 1)) x := by
  decide +kernel

private theorem augmentation_positive : ∀ q j x,
    augmentationChart.inclusion (augmentationChart.coordinates
      (representation (generators q) (augmentationChart.inclusion (Pi.single j 1)))) x =
      representation (generators q) (augmentationChart.inclusion (Pi.single j 1)) x := by
  decide +kernel

private theorem augmentation_negative : ∀ q j x,
    augmentationChart.inclusion (augmentationChart.coordinates
      (representation (generators q)⁻¹ (augmentationChart.inclusion (Pi.single j 1)))) x =
      representation (generators q)⁻¹ (augmentationChart.inclusion (Pi.single j 1)) x := by
  decide +kernel

def constants : Subrepresentation representation :=
  constantChart.subrepresentationOfGenerators representation generators generators_full
    (fun q j ↦ (constantChart.mem_iff _).mpr (funext (constant_positive q j)))
    (fun q j ↦ (constantChart.mem_iff _).mpr (funext (constant_negative q j)))

def augmentation : Subrepresentation representation :=
  augmentationChart.subrepresentationOfGenerators representation generators generators_full
    (fun q j ↦ (augmentationChart.mem_iff _).mpr (funext (augmentation_positive q j)))
    (fun q j ↦ (augmentationChart.mem_iff _).mpr (funext (augmentation_negative q j)))

def rectangleIndex : Fin 4 × Fin 2 ≃ Fin 8 := finProdFinEquiv

def rectangularCoordinates :
    (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → Fin 2 → ZMod 2) where
  toFun v i j := v (rectangleIndex (i, j))
  invFun v q := v (rectangleIndex.symm q).1 (rectangleIndex.symm q).2
  left_inv v := by funext q; exact congrArg v (rectangleIndex.apply_symm_apply q)
  right_inv v := by
    funext i j
    change v (rectangleIndex.symm (rectangleIndex (i, j))).1
      (rectangleIndex.symm (rectangleIndex (i, j))).2 = v i j
    rw [rectangleIndex.symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def matrixCoordinates (i j : Fin 4) : Module.End (ZMod 2) (Fin 8 → ZMod 2) :=
  rectangularCoordinates.symm.toLinearMap.comp
    ((LinearMap.single (ZMod 2) (fun _ : Fin 4 ↦ Fin 2 → ZMod 2) i).comp
      ((LinearMap.proj j).comp rectangularCoordinates.toLinearMap))

def normOperator (g : Top) : Module.End (ZMod 2) Vector :=
  1 + representation g + representation g ^ 2

def normScalar (g : Top) : (ZMod 2)[Top] :=
  1 + MonoidAlgebra.single g 1 + MonoidAlgebra.single g 1 ^ 2

theorem normOperator_eq (g : Top) :
    normOperator g = representation.asAlgebraHom (normScalar g) := by
  simp only [normOperator, normScalar, map_add, map_pow, map_one,
    Representation.asAlgebraHom_single, one_smul]

def constantOperator : Module.End (ZMod 2) (Fin 4 → ZMod 2) :=
  BinaryLocalAlternatingFourPolynomial.operator (ZMod 2)

def constantActionOperator : Module.End (ZMod 2) Vector :=
  normOperator a * representation d * normOperator a + 1 + representation a ^ 2

def constantActionScalar : (ZMod 2)[Top] :=
  normScalar a * MonoidAlgebra.single d 1 * normScalar a + 1 +
    MonoidAlgebra.single a 1 ^ 2

theorem constantActionOperator_eq :
    constantActionOperator = representation.asAlgebraHom constantActionScalar := by
  simp only [constantActionOperator, constantActionScalar, map_mul, map_add, map_pow,
    map_one, Representation.asAlgebraHom_single, one_smul, ← normOperator_eq]

def matrixOperator (i j : Fin 4) : Module.End (ZMod 2) Vector :=
  representation (transport i) * (normOperator t * (1 + normOperator u)) *
    representation (transport j)⁻¹

def matrixScalar (i j : Fin 4) : (ZMod 2)[Top] :=
  MonoidAlgebra.single (transport i) 1 * (normScalar t * (1 + normScalar u)) *
    MonoidAlgebra.single (transport j)⁻¹ 1

theorem matrixOperator_eq (i j : Fin 4) :
    matrixOperator i j = representation.asAlgebraHom (matrixScalar i j) := by
  simp only [matrixOperator, matrixScalar, map_mul, map_add, map_one,
    Representation.asAlgebraHom_single, one_smul, ← normOperator_eq]

private theorem constant_operator_basis : ∀ (j : Fin 4) (x : Fin 12),
    constantActionOperator (constantChart.inclusion (Pi.single j 1)) x =
      constantChart.inclusion (constantOperator (Pi.single j 1)) x := by
  decide +kernel

theorem constant_operator (v : Fin 4 → ZMod 2) :
    constantActionOperator (constantChart.inclusion v) =
      constantChart.inclusion (constantOperator v) := by
  have hm : constantActionOperator.comp constantChart.inclusion =
      constantChart.inclusion.comp constantOperator := by
    apply (Pi.basisFun (ZMod 2) (Fin 4)).ext
    intro j
    rw [Pi.basisFun_apply]
    exact funext (constant_operator_basis j)
  exact LinearMap.congr_fun hm v

private theorem matrix_basis : ∀ (i j : Fin 4) (q : Fin 8) (x : Fin 12),
    matrixOperator i j (augmentationChart.inclusion (Pi.single q 1)) x =
      augmentationChart.inclusion (matrixCoordinates i j (Pi.single q 1)) x := by
  decide +kernel

theorem matrix_action (i j : Fin 4) (v : Fin 8 → ZMod 2) :
    matrixOperator i j (augmentationChart.inclusion v) =
      augmentationChart.inclusion (matrixCoordinates i j v) := by
  have hm : (matrixOperator i j).comp augmentationChart.inclusion =
      augmentationChart.inclusion.comp (matrixCoordinates i j) := by
    apply (Pi.basisFun (ZMod 2) (Fin 8)).ext
    intro q
    rw [Pi.basisFun_apply]
    exact funext (matrix_basis i j q)
  exact LinearMap.congr_fun hm v

def projectionOperator : Module.End (ZMod 2) Vector := normOperator t * normOperator u
def projectionScalar : (ZMod 2)[Top] := normScalar t * normScalar u

theorem projectionOperator_eq : projectionOperator = representation.asAlgebraHom projectionScalar := by
  simp only [projectionOperator, projectionScalar, map_mul, ← normOperator_eq]

private theorem projection_constant_basis : ∀ (j : Fin 4) (x : Fin 12),
    projectionOperator (constantChart.inclusion (Pi.single j 1)) x =
      constantChart.inclusion (Pi.single j 1) x := by decide +kernel

private theorem projection_augmentation_basis : ∀ (j : Fin 8) (x : Fin 12),
    projectionOperator (augmentationChart.inclusion (Pi.single j 1)) x = 0 := by
  decide +kernel

theorem projection_constant (v : Fin 4 → ZMod 2) :
    projectionOperator (constantChart.inclusion v) = constantChart.inclusion v := by
  have hm : projectionOperator.comp constantChart.inclusion = constantChart.inclusion := by
    apply (Pi.basisFun (ZMod 2) (Fin 4)).ext
    intro j
    rw [Pi.basisFun_apply]
    exact funext (projection_constant_basis j)
  exact LinearMap.congr_fun hm v

theorem projection_augmentation (v : Fin 8 → ZMod 2) :
    projectionOperator (augmentationChart.inclusion v) = 0 := by
  have hm : projectionOperator.comp augmentationChart.inclusion = 0 := by
    apply (Pi.basisFun (ZMod 2) (Fin 8)).ext
    intro j
    rw [Pi.basisFun_apply]
    exact funext (projection_augmentation_basis j)
  exact LinearMap.congr_fun hm v

private theorem decomposition_basis : ∀ (i x : Fin 12),
    (constantChart.inclusion.comp constantChart.coordinates +
      augmentationChart.inclusion.comp augmentationChart.coordinates)
        (Pi.single i 1) x = (Pi.single i 1 : Vector) x := by decide +kernel

theorem decomposition (v : Vector) :
    constantChart.inclusion (constantChart.coordinates v) +
      augmentationChart.inclusion (augmentationChart.coordinates v) = v := by
  have hm : constantChart.inclusion.comp constantChart.coordinates +
      augmentationChart.inclusion.comp augmentationChart.coordinates = LinearMap.id := by
    apply (Pi.basisFun (ZMod 2) (Fin 12)).ext
    intro i
    rw [Pi.basisFun_apply]
    exact funext (decomposition_basis i)
  exact LinearMap.congr_fun hm v

end PrimitiveAffineDegreeTwoTwelveRow133NaturalCoordinates
end SymmetricSubgroupAsymptotics

end

end
