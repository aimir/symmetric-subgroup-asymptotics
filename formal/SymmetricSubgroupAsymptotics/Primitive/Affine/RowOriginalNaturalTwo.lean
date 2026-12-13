import SymmetricSubgroupAsymptotics.GroupTheory.LiteralCyclicOrbitWitness
import SymmetricSubgroupAsymptotics.GroupTheory.DerivedGeneratorWords
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelvePairFiniteCatalogueRowsTo
import SymmetricSubgroupAsymptotics.Primitive.Affine.RowOriginalQuartetFrame
section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row49OriginalNaturalTwo
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
def witness : LiteralCyclicOrbitWitness Row49Top 2 where
  element := closureGenerators row49Generators 1 * closureGenerators row49Generators 2 *
    closureGenerators row49Generators 0
  representative := ![0,1]
  orbitIndex := ![0,1,0,0,0,1,1,1,0,0,1,1]
  exponent := ![0,0,1,5,4,4,3,1,3,2,5,2]
  point_eq := by decide +kernel
theorem natural_two : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row49Interface.top (Fin 12)) 2 :=
  witness.uniform _
end SymmetricSubgroupAsymptotics.Row49OriginalNaturalTwo

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row62OriginalNaturalTwo
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue

def witness : LiteralCyclicOrbitWitness Row62Top 2 where
  element := closureGenerators row62Generators 0 * closureGenerators row62Generators 2
  representative := ![0,2]
  orbitIndex := ![0,0,1,0,0,1,0,0,1,0,0,1]
  exponent := ![0,3,0,6,1,1,4,7,2,2,5,3]
  point_eq := by decide +kernel

theorem natural_two : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row62Interface.top (Fin 12)) 2 :=
  witness.uniform _
end SymmetricSubgroupAsymptotics.Row62OriginalNaturalTwo

end

end

section

/-! The original second generator has two literal six-point orbits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row147OriginalNaturalTwo
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue

def witness : LiteralCyclicOrbitWitness row147Interface.top 2 where
  element := closureGenerators row147Generators 1
  representative := ![0, 1]
  orbitIndex := ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]
  exponent := ![0, 0, 3, 5, 2, 2, 5, 1, 4, 4, 1, 3]
  point_eq := by decide +kernel

theorem natural_two : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row147Interface.top (Fin 12)) 2 :=
  witness.uniform _

end SymmetricSubgroupAsymptotics.Row147OriginalNaturalTwo

end

end
