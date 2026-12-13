import SymmetricSubgroupAsymptotics.Binary.BinaryKleinNormTriplePolynomial
import SymmetricSubgroupAsymptotics.GroupTheory.DerivedGeneratorWords
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelvePairFiniteCatalogueRowsTo
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveRowNaturalCoordinates
import SymmetricSubgroupAsymptotics.GroupTheory.ModuleGeneratorMatrixPolynomialFibres
import SymmetricSubgroupAsymptotics.Primitive.Affine.ModuleGeneratorPrincipalCoordinates
import SymmetricSubgroupAsymptotics.GroupTheory.ModuleGeneratorUniformProjection
import SymmetricSubgroupAsymptotics.GroupTheory.RepresentationModuleGeneratorTransport
import SymmetricSubgroupAsymptotics.GroupTheory.ModuleGeneratorMatrixUnits
import SymmetricSubgroupAsymptotics.Binary.BinaryQuaternaryTriplePolynomial
section

/-! The original row4 natural bound at its retained capacity three.
The normal Klein-four norm supplies a shared radical operator. Its
three polynomial generators bound every invariant subspace by the PID
theorem, with a literal basis check on the original twelve points. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwelveRow4NaturalModule

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue

def t : Row4Top := closureGenerators row4Generators 0
def s : Row4Top := closureGenerators row4Generators 1
def u : Row4Top := t * s * t⁻¹ * s⁻¹
def v : Row4Top := t * u * t⁻¹

theorem natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row4Interface.top (Fin 12)) 3 := by
  apply BinaryKleinNormTriplePolynomial.uniform_of_basis _ t u v
  decide +kernel

end PrimitiveAffineDegreeTwoTwelveRow4NaturalModule
end SymmetricSubgroupAsymptotics

end

end

section

/-! The exact row5 natural module is uniformly cyclic. On its augmentation,
two polynomial fibre generators occupy two matrix rows. Its block
constants are a cyclic polynomial module, and the actual ternary average
shares the one generator position across both summands. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical MonoidAlgebra Polynomial

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwelveRow5NaturalModule

open PrimitiveAffineDegreeTwoTwelveRow5NaturalCoordinates

abbrev ActingRing := (ZMod 2)[Top]

def constantCoordinates : constants.asSubmodule ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
  constantChart.equiv.symm

def augmentationCoordinates : augmentation.asSubmodule ≃ₗ[ZMod 2]
    (Fin 2 → Fin 4 → ZMod 2) :=
  augmentationChart.equiv.symm.trans rectangularCoordinates

private theorem constant_operator_action (x : constants.asSubmodule) :
    constantCoordinates.symm (constantOperator (constantCoordinates x)) =
      (MonoidAlgebra.single s 1 : ActingRing) • x := by
  apply Subtype.ext
  have hx : constantChart.inclusion (constantChart.coordinates x.1) = x.1 :=
    (constantChart.mem_iff _).mp x.property
  change constantChart.inclusion (constantOperator (constantChart.coordinates x.1)) =
    representation.asAlgebraHom (MonoidAlgebra.single s 1) x.1
  rw [Representation.asAlgebraHom_single, one_smul, ← constant_operator, hx]

theorem constants_uniform (W : Submodule ActingRing constants.asSubmodule) :
    ModuleGeneratedBy ActingRing W 1 := by
  refine ModuleGeneratedBy.one_of_polynomial_coordinates
    (R := ActingRing) (M := constants.asSubmodule) (K := ZMod 2)
    constantCoordinates.toAddEquiv constantOperator ?_ ?_ _
    constantWitness.polynomial_span W
  · intro S z x hx
    change constantCoordinates.symm (z • constantCoordinates x) ∈ S
    rw [map_smul, LinearEquiv.symm_apply_apply]
    exact S.smul_of_tower_mem z hx
  · intro S x hx
    change constantCoordinates.symm (constantOperator (constantCoordinates x)) ∈ S
    rw [constant_operator_action]
    exact S.smul_mem (MonoidAlgebra.single s 1) hx

private theorem augmentation_matrix_action (i j : Fin 2) (x : augmentation.asSubmodule) :
    augmentationCoordinates (matrixScalar i j • x) =
      Pi.single i (augmentationCoordinates x j) := by
  have hx : augmentationChart.inclusion (augmentationChart.coordinates x.1) = x.1 :=
    (augmentationChart.mem_iff _).mp x.property
  change rectangularCoordinates (augmentationChart.coordinates
      (representation.asAlgebraHom (matrixScalar i j) x.1)) =
    Pi.single i (rectangularCoordinates (augmentationChart.coordinates x.1) j)
  rw [← matrixOperator_eq]
  calc
    rectangularCoordinates (augmentationChart.coordinates (matrixOperator i j x.1)) =
        rectangularCoordinates (augmentationChart.coordinates
          (matrixOperator i j (augmentationChart.inclusion (augmentationChart.coordinates x.1)))) := by
      rw [hx]
    _ = rectangularCoordinates (matrixCoordinates i j (augmentationChart.coordinates x.1)) := by
      rw [matrix_action, augmentationChart.left_inverse]
    _ = Pi.single i (rectangularCoordinates (augmentationChart.coordinates x.1) j) :=
      rectangularCoordinates.apply_symm_apply _

private theorem augmentation_fibre_action (x : augmentation.asSubmodule) :
    augmentationCoordinates ((MonoidAlgebra.single s 1 ^ 2 : ActingRing) • x) =
      fun i ↦ fibreOperator (augmentationCoordinates x i) := by
  have hx : augmentationChart.inclusion (augmentationChart.coordinates x.1) = x.1 :=
    (augmentationChart.mem_iff _).mp x.property
  change rectangularCoordinates (augmentationChart.coordinates
      (representation.asAlgebraHom (MonoidAlgebra.single s 1 ^ 2) x.1)) =
    fun i ↦ fibreOperator (rectangularCoordinates (augmentationChart.coordinates x.1) i)
  rw [map_pow, Representation.asAlgebraHom_single, one_smul]
  calc
    rectangularCoordinates (augmentationChart.coordinates ((representation s ^ 2) x.1)) =
        rectangularCoordinates (augmentationChart.coordinates
          ((representation s ^ 2) (augmentationChart.inclusion (augmentationChart.coordinates x.1)))) := by
      rw [hx]
    _ = rectangularCoordinates (fibreCoordinates (augmentationChart.coordinates x.1)) := by
      rw [fibre_action, augmentationChart.left_inverse]
    _ = fun i ↦ fibreOperator (rectangularCoordinates (augmentationChart.coordinates x.1) i) :=
      rectangularCoordinates.apply_symm_apply _

set_option maxHeartbeats 1000000 in
theorem augmentation_uniform (W : Submodule ActingRing augmentation.asSubmodule) :
    ModuleGeneratedBy ActingRing W 1 :=
  ModuleGeneratedBy.one_of_matrixUnits_of_polynomial (R := ActingRing) (M := augmentation.asSubmodule) augmentationCoordinates
    matrixScalar augmentation_matrix_action (MonoidAlgebra.single s 1 ^ 2)
    fibreOperator augmentation_fibre_action _ fibreWitness.polynomial_span W

private theorem projection_constants (x : constants.asSubmodule) :
    projectionScalar • (x : representation.asModule) = x := by
  have hx : constantChart.inclusion (constantChart.coordinates x.1) = x.1 :=
    (constantChart.mem_iff _).mp x.property
  change representation.asAlgebraHom projectionScalar x.1 = x.1
  rw [← projectionOperator_eq]
  calc
    projectionOperator x.1 =
        projectionOperator (constantChart.inclusion (constantChart.coordinates x.1)) := by rw [hx]
    _ = constantChart.inclusion (constantChart.coordinates x.1) := projection_constant _
    _ = x.1 := hx

private theorem projection_augmentation (x : augmentation.asSubmodule) :
    projectionScalar • (x : representation.asModule) = 0 := by
  have hx : augmentationChart.inclusion (augmentationChart.coordinates x.1) = x.1 :=
    (augmentationChart.mem_iff _).mp x.property
  change representation.asAlgebraHom projectionScalar x.1 = 0
  rw [← projectionOperator_eq]
  calc
    projectionOperator x.1 =
        projectionOperator (augmentationChart.inclusion (augmentationChart.coordinates x.1)) := by rw [hx]
    _ = 0 := PrimitiveAffineDegreeTwoTwelveRow5NaturalCoordinates.projection_augmentation _

private theorem pieces_sup : constants.asSubmodule ⊔ augmentation.asSubmodule = ⊤ := by
  apply top_unique
  intro x _
  apply Submodule.mem_sup.mpr
  refine ⟨constantChart.inclusion (constantChart.coordinates x), ?_,
    augmentationChart.inclusion (augmentationChart.coordinates x), ?_, decomposition x⟩
  · exact ⟨constantChart.coordinates x, rfl⟩
  · exact ⟨augmentationChart.coordinates x, rfl⟩

theorem natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) Top (Fin 12)) 1 := by
  apply (uniformSubrepresentationGeneratorBound_iff_submodule representation 1).mpr
  exact ModuleGeneratedBy.uniform_of_projected_submodules
    constants.asSubmodule augmentation.asSubmodule projectionScalar
    projection_constants projection_augmentation pieces_sup 1
    constants_uniform augmentation_uniform

end PrimitiveAffineDegreeTwoTwelveRow5NaturalModule
end SymmetricSubgroupAsymptotics

end

end

section

/-! Every invariant subspace of the literal row-17 natural binary module
is cyclic. The proof uses matrix units on its eight-dimensional
augmentation, a cyclic polynomial module on the four block constants,
and the actual group-algebra projector separating these two parts. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical MonoidAlgebra Polynomial BigOperators

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwelveRow17NaturalModule

open PrimitiveAffineDegreeTwoTwelveRow17NaturalCoordinates

abbrev ActingRing := (ZMod 2)[Top]

/-- All invariant submodules of the two augmentation copies are cyclic,
with no enumeration or separate semisimplicity hypothesis. -/
theorem augmentation_uniform (W : Submodule ActingRing augmentation.asSubmodule) :
    ModuleGeneratedBy ActingRing W 1 := by
  let e : augmentation.asSubmodule ≃ₗ[ZMod 2] Rect :=
    augmentationChart.equiv.symm.trans rectangularCoordinates
  apply ModuleGeneratedBy.one_of_matrixUnits (R := ActingRing) (M := augmentation.asSubmodule)
    (by decide : 2 ≤ 4) e unitScalar
  intro i j x
  have hx : augmentationChart.inclusion (augmentationChart.coordinates x.1) = x.1 :=
    (augmentationChart.mem_iff _).mp x.property
  change rectangularCoordinates (augmentationChart.coordinates
      (representation.asAlgebraHom (unitScalar i j) x.1)) =
    Pi.single i (rectangularCoordinates (augmentationChart.coordinates x.1) j)
  rw [← unitOperator_eq]
  calc
    rectangularCoordinates (augmentationChart.coordinates (unitOperator i j x.1)) =
        rectangularCoordinates (augmentationChart.coordinates
          (unitOperator i j (augmentationChart.inclusion (augmentationChart.coordinates x.1)))) := by
      rw [hx]
    _ = rectangularCoordinates (rowUnit i j (augmentationChart.coordinates x.1)) := by
      rw [unit_apply, augmentationChart.left_inverse]
    _ = Pi.single i (rectangularCoordinates (augmentationChart.coordinates x.1) j) :=
      rectangularCoordinates.apply_symm_apply _

private theorem constants_polynomial_span :
    Submodule.span (ZMod 2)[X]
      (Set.range (fun _ : Fin 1 ↦ Module.AEval'.of (constants.toRepresentation s)
        (constantChart.equiv (Pi.single 0 1)))) = ⊤ := by
  let sigma := constants.toRepresentation
  let b : Fin 4 → constants.toSubmodule := fun i ↦ constantChart.equiv (Pi.single i 1)
  let e := Module.AEval'.of (sigma s)
  let code : Fin 1 → Module.AEval' (sigma s) := fun _ ↦ e (b 0)
  let P : Submodule (ZMod 2)[X] (Module.AEval' (sigma s)) :=
    Submodule.span (ZMod 2)[X] (Set.range code)
  have horbit (i : Fin 4) : sigma (s ^ i.val) (b 0) = b i := by
    apply Subtype.ext
    exact constant_orbit i
  have hb (i : Fin 4) : e (b i) ∈ P := by
    have hbase : e (b 0) ∈ P :=
      Submodule.subset_span ⟨0, rfl⟩
    have hpow := P.smul_mem ((Polynomial.X : (ZMod 2)[X]) ^ i.val) hbase
    have heq : ((Polynomial.X : (ZMod 2)[X]) ^ i.val) • e (b 0) =
        e (sigma (s ^ i.val) (b 0)) := by
      rw [Module.AEval'.X_pow_smul_of, map_pow]
      rfl
    rwa [heq, horbit] at hpow
  have hall (x : constants.toSubmodule) : e x ∈ P := by
    let v : Fin 4 → ZMod 2 := constantChart.equiv.symm x
    have hv : (∑ i : Fin 4, v i • (Pi.single i 1 : Fin 4 → ZMod 2)) = v := by
      ext j
      simp [Pi.single_apply, mul_ite]
    have hx : (∑ i : Fin 4, v i • b i) = x := by
      calc
        (∑ i : Fin 4, v i • b i) =
            constantChart.equiv (∑ i : Fin 4, v i • (Pi.single i 1)) := by
          simp only [map_sum, map_smul, b]
        _ = x := by
          rw [hv]
          exact constantChart.equiv.apply_symm_apply x
    have hm : (∑ i : Fin 4, v i • e (b i)) ∈ P :=
      P.sum_mem (fun i _ ↦ P.smul_of_tower_mem (v i) (hb i))
    have heq : (∑ i : Fin 4, v i • e (b i)) = e x := by
      simpa only [map_sum, map_smul] using! congrArg e hx
    exact heq ▸ hm
  apply top_unique
  intro x _
  simpa only [LinearEquiv.apply_symm_apply] using! hall (e.symm x)

theorem constants_uniform (W : Submodule ActingRing constants.asSubmodule) :
    ModuleGeneratedBy ActingRing W 1 := by
  have hrep : UniformSubrepresentationGeneratorBound constants.toRepresentation 1 :=
    uniformSubrepresentationGeneratorBound_of_polynomial constants.toRepresentation s _
      constants_polynomial_span
  have hmodule := (uniformSubrepresentationGeneratorBound_iff_submodule
    constants.toRepresentation 1).mp hrep
  exact ModuleGeneratedBy.uniform_congr (R := ActingRing) (N := constants.asSubmodule)
    (subrepresentationModuleEquiv constants) hmodule W

private theorem projection_constants (x : constants.asSubmodule) :
    projectionScalar • (x : representation.asModule) = x := by
  have hx : constantChart.inclusion (constantChart.coordinates x.1) = x.1 :=
    (constantChart.mem_iff _).mp x.property
  change representation.asAlgebraHom projectionScalar x.1 = x.1
  rw [← projectionOperator_eq]
  calc
    projectionOperator x.1 =
        projectionOperator (constantChart.inclusion (constantChart.coordinates x.1)) := by rw [hx]
    _ = constantChart.inclusion (constantChart.coordinates x.1) := projection_constant _
    _ = x.1 := hx

private theorem projection_augmentation (x : augmentation.asSubmodule) :
    projectionScalar • (x : representation.asModule) = 0 := by
  have hx : augmentationChart.inclusion (augmentationChart.coordinates x.1) = x.1 :=
    (augmentationChart.mem_iff _).mp x.property
  change representation.asAlgebraHom projectionScalar x.1 = 0
  rw [← projectionOperator_eq]
  calc
    projectionOperator x.1 =
        projectionOperator (augmentationChart.inclusion (augmentationChart.coordinates x.1)) := by
      rw [hx]
    _ = 0 := PrimitiveAffineDegreeTwoTwelveRow17NaturalCoordinates.projection_augmentation _

private theorem pieces_sup : constants.asSubmodule ⊔ augmentation.asSubmodule = ⊤ := by
  apply top_unique
  intro x _
  apply Submodule.mem_sup.mpr
  refine ⟨constantChart.inclusion (constantChart.coordinates x), ?_,
    augmentationChart.inclusion (augmentationChart.coordinates x), ?_, decomposition x⟩
  · exact ⟨constantChart.coordinates x, rfl⟩
  · exact ⟨augmentationChart.coordinates x, rfl⟩

/-- The exact original row-17 natural module has uniform generator bound
one, including submodules meeting both projected summands. -/
theorem natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) Top (Fin 12)) 1 := by
  apply (uniformSubrepresentationGeneratorBound_iff_submodule representation 1).mpr
  exact ModuleGeneratedBy.uniform_of_projected_submodules
    constants.asSubmodule augmentation.asSubmodule projectionScalar
    projection_constants projection_augmentation pieces_sup 1
    constants_uniform augmentation_uniform

end PrimitiveAffineDegreeTwoTwelveRow17NaturalModule
end SymmetricSubgroupAsymptotics

end

end

section

/-! The literal row20 natural module is uniformly cyclic. The actual
ternary projector separates four binary coordinates from four quadratic
coordinates. On both pieces the same local alternating operator is
cyclic over the appropriate polynomial ring. Quadratic scalars are
realized by the original central three-cycle, so this bounds every
original invariant submodule. The projector shares one generator slot. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical MonoidAlgebra Polynomial

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwelveRow20NaturalModule

open PrimitiveAffineDegreeTwoTwelveRow20NaturalCoordinates

abbrev ActingRing := (ZMod 2)[Top]

def constantCoordinates : constants.asSubmodule ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
  constantChart.equiv.symm

def quadraticCoordinates : augmentation.asSubmodule ≃ₗ[ZMod 2] (Fin 4 → Scalar) :=
  augmentationChart.equiv.symm.trans fieldCoordinates

private theorem constant_operator_action (x : constants.asSubmodule) :
    constantCoordinates.symm
      (BinaryLocalAlternatingFourPolynomial.operator (ZMod 2) (constantCoordinates x)) =
      operatorScalar • x := by
  apply Subtype.ext
  have hx : constantChart.inclusion (constantChart.coordinates x.1) = x.1 :=
    (constantChart.mem_iff _).mp x.property
  change constantChart.inclusion
      (BinaryLocalAlternatingFourPolynomial.operator (ZMod 2)
        (constantChart.coordinates x.1)) =
    representation.asAlgebraHom operatorScalar x.1
  rw [← operator_eq, ← constant_operator, hx]

private theorem quadratic_operator_action (x : augmentation.asSubmodule) :
    quadraticCoordinates.symm
      (BinaryLocalAlternatingFourPolynomial.operator Scalar (quadraticCoordinates x)) =
      operatorScalar • x := by
  apply Subtype.ext
  have hx : augmentationChart.inclusion (augmentationChart.coordinates x.1) = x.1 :=
    (augmentationChart.mem_iff _).mp x.property
  change augmentationChart.inclusion
      (coordinateOperator (augmentationChart.coordinates x.1)) =
    representation.asAlgebraHom operatorScalar x.1
  rw [← operator_eq, ← augmentation_operator, hx]

private theorem quadratic_omega_action (x : augmentation.asSubmodule) :
    quadraticCoordinates.symm (BinaryQuadraticField.omega • quadraticCoordinates x) =
      (MonoidAlgebra.single c⁻¹ 1 : ActingRing) • x := by
  apply Subtype.ext
  have hx : augmentationChart.inclusion (augmentationChart.coordinates x.1) = x.1 :=
    (augmentationChart.mem_iff _).mp x.property
  change augmentationChart.inclusion
      (omegaOperator (augmentationChart.coordinates x.1)) =
    representation.asAlgebraHom (MonoidAlgebra.single c⁻¹ 1) x.1
  rw [Representation.asAlgebraHom_single, one_smul, ← omega_apply, hx]

private theorem quadratic_scalar_action (z : Scalar) (x : augmentation.asSubmodule) :
    quadraticCoordinates.symm (z • quadraticCoordinates x) =
      z.re • x + z.im • quadraticCoordinates.symm
        (BinaryQuadraticField.omega • quadraticCoordinates x) := by
  apply quadraticCoordinates.injective
  rw [quadraticCoordinates.apply_symm_apply, map_add,
    quadraticCoordinates.map_smul z.re x, quadraticCoordinates.map_smul z.im _,
    quadraticCoordinates.apply_symm_apply]
  calc
    z • quadraticCoordinates x =
        (z.re • (1 : Scalar) + z.im • BinaryQuadraticField.omega) • quadraticCoordinates x :=
      congrArg (fun t : Scalar ↦ t • quadraticCoordinates x) (BinaryQuadraticField.scalar_eq z)
    _ = z.re • quadraticCoordinates x +
        z.im • (BinaryQuadraticField.omega • quadraticCoordinates x) := by
      rw [add_smul]
      simp only [smul_assoc, one_smul]

theorem constants_uniform (W : Submodule ActingRing constants.asSubmodule) :
    ModuleGeneratedBy ActingRing W 1 := by
  refine ModuleGeneratedBy.one_of_polynomial_coordinates
    (R := ActingRing) (M := constants.asSubmodule) (K := ZMod 2)
    constantCoordinates.toAddEquiv
    (BinaryLocalAlternatingFourPolynomial.operator (ZMod 2)) ?_ ?_ _
    BinaryLocalAlternatingFourPolynomial.binaryWitness.polynomial_span W
  · intro S z x hx
    change constantCoordinates.symm (z • constantCoordinates x) ∈ S
    rw [map_smul, LinearEquiv.symm_apply_apply]
    exact S.smul_of_tower_mem z hx
  · intro S x hx
    change constantCoordinates.symm
      (BinaryLocalAlternatingFourPolynomial.operator (ZMod 2) (constantCoordinates x)) ∈ S
    rw [constant_operator_action]
    exact S.smul_mem operatorScalar hx

theorem augmentation_uniform (W : Submodule ActingRing augmentation.asSubmodule) :
    ModuleGeneratedBy ActingRing W 1 := by
  refine ModuleGeneratedBy.one_of_polynomial_coordinates
    (R := ActingRing) (M := augmentation.asSubmodule) (K := Scalar)
    quadraticCoordinates.toAddEquiv
    (BinaryLocalAlternatingFourPolynomial.operator Scalar) ?_ ?_ _
    BinaryLocalAlternatingFourPolynomial.quadraticWitness.polynomial_span W
  · intro S z x hx
    change quadraticCoordinates.symm (z • quadraticCoordinates x) ∈ S
    rw [quadratic_scalar_action, quadratic_omega_action]
    exact S.add_mem (S.smul_of_tower_mem z.re hx)
      (S.smul_of_tower_mem z.im (S.smul_mem (MonoidAlgebra.single c⁻¹ 1) hx))
  · intro S x hx
    change quadraticCoordinates.symm
      (BinaryLocalAlternatingFourPolynomial.operator Scalar (quadraticCoordinates x)) ∈ S
    rw [quadratic_operator_action]
    exact S.smul_mem operatorScalar hx

private theorem projection_constants (x : constants.asSubmodule) :
    projectionScalar • (x : representation.asModule) = x := by
  have hx : constantChart.inclusion (constantChart.coordinates x.1) = x.1 :=
    (constantChart.mem_iff _).mp x.property
  change representation.asAlgebraHom projectionScalar x.1 = x.1
  rw [← projectionOperator_eq]
  calc
    projectionOperator x.1 =
        projectionOperator (constantChart.inclusion (constantChart.coordinates x.1)) := by rw [hx]
    _ = constantChart.inclusion (constantChart.coordinates x.1) := projection_constant _
    _ = x.1 := hx

private theorem projection_augmentation (x : augmentation.asSubmodule) :
    projectionScalar • (x : representation.asModule) = 0 := by
  have hx : augmentationChart.inclusion (augmentationChart.coordinates x.1) = x.1 :=
    (augmentationChart.mem_iff _).mp x.property
  change representation.asAlgebraHom projectionScalar x.1 = 0
  rw [← projectionOperator_eq]
  calc
    projectionOperator x.1 =
        projectionOperator (augmentationChart.inclusion (augmentationChart.coordinates x.1)) := by
      rw [hx]
    _ = 0 := PrimitiveAffineDegreeTwoTwelveRow20NaturalCoordinates.projection_augmentation _

private theorem pieces_sup : constants.asSubmodule ⊔ augmentation.asSubmodule = ⊤ := by
  apply top_unique
  intro x _
  apply Submodule.mem_sup.mpr
  refine ⟨constantChart.inclusion (constantChart.coordinates x), ?_,
    augmentationChart.inclusion (augmentationChart.coordinates x), ?_, decomposition x⟩
  · exact ⟨constantChart.coordinates x, rfl⟩
  · exact ⟨augmentationChart.coordinates x, rfl⟩

/-- The exact original row20 natural module has uniform generator bound
one, including invariant submodules meeting both projected summands. -/
theorem natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) Top (Fin 12)) 1 := by
  apply (uniformSubrepresentationGeneratorBound_iff_submodule representation 1).mpr
  exact ModuleGeneratedBy.uniform_of_projected_submodules
    constants.asSubmodule augmentation.asSubmodule projectionScalar
    projection_constants projection_augmentation pieces_sup 1
    constants_uniform augmentation_uniform

end PrimitiveAffineDegreeTwoTwelveRow20NaturalModule
end SymmetricSubgroupAsymptotics

end

end

section

/-! The original row31 generators realize the two operators in the
quaternary three-block template. This establishes the retained natural
capacity two directly on the original top and its original points. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwelveRow31NaturalModule

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue

abbrev Top := Row31Top

def t : Top := closureGenerators row31Generators 0
def s : Top := closureGenerators row31Generators 1

def representation := permutationFunctionRepresentation (ZMod 2) Top (Fin 12)

theorem translation_binding :
    (t : Equiv.Perm (Fin 12)) = BinaryQuaternaryTriplePolynomial.translation := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem rotation_binding :
    (s : Equiv.Perm (Fin 12)) = BinaryQuaternaryTriplePolynomial.rotation := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem translation_action : representation t =
    BinaryQuaternaryTriplePolynomial.representation
      BinaryQuaternaryTriplePolynomial.translation := by
  apply LinearMap.ext
  intro v
  funext x
  change v ((t : Equiv.Perm (Fin 12))⁻¹ x) =
    v (BinaryQuaternaryTriplePolynomial.translation⁻¹ x)
  rw [translation_binding]

theorem rotation_action : representation s =
    BinaryQuaternaryTriplePolynomial.representation
      BinaryQuaternaryTriplePolynomial.rotation := by
  apply LinearMap.ext
  intro v
  funext x
  change v ((s : Equiv.Perm (Fin 12))⁻¹ x) =
    v (BinaryQuaternaryTriplePolynomial.rotation⁻¹ x)
  rw [rotation_binding]

theorem natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row31Interface.top (Fin 12)) 2 :=
  BinaryQuaternaryTriplePolynomial.uniform representation t s
    translation_action rotation_action

end PrimitiveAffineDegreeTwoTwelveRow31NaturalModule
end SymmetricSubgroupAsymptotics

end

end

section

/-! The four-by-two augmentation coordinates are uniformly cyclic by
actual matrix units. The A4 block constants are uniformly cyclic by
their checked polynomial operator. Two ternary norms project onto the
constants, allowing the same generator position to serve both pieces. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical MonoidAlgebra

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwelveRow133NaturalModule

open PrimitiveAffineDegreeTwoTwelveRow133NaturalCoordinates

abbrev ActingRing := (ZMod 2)[Top]

def constantCoordinates : constants.asSubmodule ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
  constantChart.equiv.symm

def augmentationCoordinates : augmentation.asSubmodule ≃ₗ[ZMod 2]
    (Fin 4 → Fin 2 → ZMod 2) :=
  augmentationChart.equiv.symm.trans rectangularCoordinates

private theorem constant_operator_action (x : constants.asSubmodule) :
    constantCoordinates.symm (constantOperator (constantCoordinates x)) =
      constantActionScalar • x := by
  apply Subtype.ext
  have hx : constantChart.inclusion (constantChart.coordinates x.1) = x.1 :=
    (constantChart.mem_iff _).mp x.property
  change constantChart.inclusion (constantOperator (constantChart.coordinates x.1)) =
    representation.asAlgebraHom constantActionScalar x.1
  rw [← constantActionOperator_eq, ← constant_operator, hx]

theorem constants_uniform (W : Submodule ActingRing constants.asSubmodule) :
    ModuleGeneratedBy ActingRing W 1 := by
  refine ModuleGeneratedBy.one_of_polynomial_coordinates
    (R := ActingRing) (M := constants.asSubmodule) (K := ZMod 2)
    constantCoordinates.toAddEquiv constantOperator ?_ ?_ _
    BinaryLocalAlternatingFourPolynomial.binaryWitness.polynomial_span W
  · intro S z x hx
    change constantCoordinates.symm (z • constantCoordinates x) ∈ S
    rw [map_smul, LinearEquiv.symm_apply_apply]
    exact S.smul_of_tower_mem z hx
  · intro S x hx
    change constantCoordinates.symm (constantOperator (constantCoordinates x)) ∈ S
    rw [constant_operator_action]
    exact S.smul_mem constantActionScalar hx

private theorem augmentation_matrix_action (i j : Fin 4) (x : augmentation.asSubmodule) :
    augmentationCoordinates (matrixScalar i j • x) =
      Pi.single i (augmentationCoordinates x j) := by
  have hx : augmentationChart.inclusion (augmentationChart.coordinates x.1) = x.1 :=
    (augmentationChart.mem_iff _).mp x.property
  change rectangularCoordinates (augmentationChart.coordinates
      (representation.asAlgebraHom (matrixScalar i j) x.1)) =
    Pi.single i (rectangularCoordinates (augmentationChart.coordinates x.1) j)
  rw [← matrixOperator_eq]
  calc
    rectangularCoordinates (augmentationChart.coordinates (matrixOperator i j x.1)) =
        rectangularCoordinates (augmentationChart.coordinates
          (matrixOperator i j (augmentationChart.inclusion (augmentationChart.coordinates x.1)))) := by
      rw [hx]
    _ = rectangularCoordinates (matrixCoordinates i j (augmentationChart.coordinates x.1)) := by
      rw [matrix_action, augmentationChart.left_inverse]
    _ = Pi.single i (rectangularCoordinates (augmentationChart.coordinates x.1) j) :=
      rectangularCoordinates.apply_symm_apply _

set_option maxHeartbeats 1000000 in
theorem augmentation_uniform (W : Submodule ActingRing augmentation.asSubmodule) :
    ModuleGeneratedBy ActingRing W 1 :=
  ModuleGeneratedBy.one_of_matrixUnits (R := ActingRing) (M := augmentation.asSubmodule) (by decide : 2 ≤ 4) augmentationCoordinates
    matrixScalar augmentation_matrix_action W

private theorem projection_constants (x : constants.asSubmodule) :
    projectionScalar • (x : representation.asModule) = x := by
  have hx : constantChart.inclusion (constantChart.coordinates x.1) = x.1 :=
    (constantChart.mem_iff _).mp x.property
  change representation.asAlgebraHom projectionScalar x.1 = x.1
  rw [← projectionOperator_eq]
  calc
    projectionOperator x.1 =
        projectionOperator (constantChart.inclusion (constantChart.coordinates x.1)) := by rw [hx]
    _ = constantChart.inclusion (constantChart.coordinates x.1) := projection_constant _
    _ = x.1 := hx

private theorem projection_augmentation (x : augmentation.asSubmodule) :
    projectionScalar • (x : representation.asModule) = 0 := by
  have hx : augmentationChart.inclusion (augmentationChart.coordinates x.1) = x.1 :=
    (augmentationChart.mem_iff _).mp x.property
  change representation.asAlgebraHom projectionScalar x.1 = 0
  rw [← projectionOperator_eq]
  calc
    projectionOperator x.1 =
        projectionOperator (augmentationChart.inclusion (augmentationChart.coordinates x.1)) := by
      rw [hx]
    _ = 0 := PrimitiveAffineDegreeTwoTwelveRow133NaturalCoordinates.projection_augmentation _

private theorem pieces_sup : constants.asSubmodule ⊔ augmentation.asSubmodule = ⊤ := by
  apply top_unique
  intro x _
  apply Submodule.mem_sup.mpr
  refine ⟨constantChart.inclusion (constantChart.coordinates x), ?_,
    augmentationChart.inclusion (augmentationChart.coordinates x), ?_, decomposition x⟩
  · exact ⟨constantChart.coordinates x, rfl⟩
  · exact ⟨augmentationChart.coordinates x, rfl⟩

theorem natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) Top (Fin 12)) 1 := by
  apply (uniformSubrepresentationGeneratorBound_iff_submodule representation 1).mpr
  exact ModuleGeneratedBy.uniform_of_projected_submodules
    constants.asSubmodule augmentation.asSubmodule projectionScalar
    projection_constants projection_augmentation pieces_sup 1
    constants_uniform augmentation_uniform

end PrimitiveAffineDegreeTwoTwelveRow133NaturalModule
end SymmetricSubgroupAsymptotics

end

end
