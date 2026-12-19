module

public import SymmetricSubgroupAsymptotics.Binary.Plane.BinaryPlaneWreathIrreducible
public import SymmetricSubgroupAsymptotics.Primitive.Wreath.PermutationalWreathLinearRepresentation
public import SymmetricSubgroupAsymptotics.GroupTheory.RepresentationPolynomialGeneratorBound
public import Mathlib.LinearAlgebra.Basis.Defs

@[expose] public section

/-! Two generators for every invariant translation subspace of an actual
cyclic-block binary-plane wreath subgroup. Local holonomy is unrestricted. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.BinaryPlaneCyclicWreathUniform
open BinaryPlanePermutationAffineEquiv BinaryPlaneWreathIrreducible

variable {R I : Type} [Group R] [MulAction R I] [Fintype I] [DecidableEq I]

def localRepresentation : Representation (ZMod 2) Linear Plane where
  toFun g := g.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev representation (C : Subgroup (W (R := R) (I := I))) :=
  (PermutationalWreathProduct.functionRepresentation
    (Q := R) (I := I) localRepresentation).comp C.subtype

end SymmetricSubgroupAsymptotics.BinaryPlaneCyclicWreathUniform
