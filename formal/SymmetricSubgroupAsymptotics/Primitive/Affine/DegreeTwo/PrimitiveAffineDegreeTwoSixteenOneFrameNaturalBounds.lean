import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoSixteenOneFrameFiniteRows
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoZeroSixteenRow1AlgebraPolynomial
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoZeroSixteenRowOrbitWitness
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoTwoAffineSixteenRowOrbitWitness
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPrimitiveSixteenRowOrbitWitness

/-!
# Uniform natural-module bounds for all sixty-four one-frame tops

Each original point action is retained. Sixty-three entries use a literal
cyclic element with at most four point orbits; the first zero-core entry
uses a four-generator group-algebra polynomial certificate. Both routes
bound every invariant submodule, without listing invariant subspaces.

The remaining one-frame packages need only their original quotient-socle
families. This file does not assume or assert those remaining families.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoSixteenOneFrameNaturalBounds

open Non2UnipotentPrefixFiniteMenu
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoSixteenOneFrameFiniteRows

/-- All 29 literal zero16 natural modules have generator bound four. -/
theorem zero16 (j : Fin 29) : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2)
      (DegreeTwoSixteenPairFiniteCatalogue.catalogue.zero16 j).top (Fin 16)) 4 := by
  fin_cases j
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow1AlgebraPolynomial.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow2OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow3OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow4OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow5OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow6OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow7OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow8OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow9OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow10OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow11OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow12OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow13OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow14OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow15OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow16OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow17OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow18OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow19OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow20OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow21OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow22OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow23OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow24OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow25OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow26OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow27OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow28OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoZeroSixteenRow29OrbitWitness.natural

/-- All 15 literal twoAffine16 natural modules have generator bound four. -/
theorem twoAffine16 (j : Fin 15) : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2)
      (DegreeTwoSixteenPairFiniteCatalogue.catalogue.twoAffine16 j).top (Fin 16)) 4 := by
  fin_cases j
  · exact PrimitiveAffineDegreeTwoTwoAffineSixteenRow1OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoTwoAffineSixteenRow2OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoTwoAffineSixteenRow3OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoTwoAffineSixteenRow4OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoTwoAffineSixteenRow5OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoTwoAffineSixteenRow6OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoTwoAffineSixteenRow7OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoTwoAffineSixteenRow8OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoTwoAffineSixteenRow9OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoTwoAffineSixteenRow10OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoTwoAffineSixteenRow11OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoTwoAffineSixteenRow12OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoTwoAffineSixteenRow13OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoTwoAffineSixteenRow14OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoTwoAffineSixteenRow15OrbitWitness.natural

/-- All 20 literal primitive16 natural modules have generator bound four. -/
theorem primitive16 (j : Fin 20) : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2)
      (DegreeTwoSixteenPairFiniteCatalogue.catalogue.primitive16 j).top (Fin 16)) 4 := by
  fin_cases j
  · exact PrimitiveAffineDegreeTwoPrimitiveSixteenRow1OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoPrimitiveSixteenRow2OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoPrimitiveSixteenRow3OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoPrimitiveSixteenRow4OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoPrimitiveSixteenRow5OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoPrimitiveSixteenRow6OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoPrimitiveSixteenRow7OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoPrimitiveSixteenRow8OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoPrimitiveSixteenRow9OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoPrimitiveSixteenRow10OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoPrimitiveSixteenRow11OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoPrimitiveSixteenRow12OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoPrimitiveSixteenRow13OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoPrimitiveSixteenRow14OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoPrimitiveSixteenRow15OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoPrimitiveSixteenRow16OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoPrimitiveSixteenRow17OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoPrimitiveSixteenRow18OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoPrimitiveSixteenRow19OrbitWitness.natural
  · exact PrimitiveAffineDegreeTwoPrimitiveSixteenRow20OrbitWitness.natural

/-- Only the quotient-socle certificates remain to assemble all one-frame rows. -/
noncomputable def ofSocleFamilies
    (zeroSocle : ∀ j : Fin 29,
      (DegreeTwoSixteenPairFiniteCatalogue.catalogue.zero16 j).normalRegistry.QuotientSocleGeneratorFamily 2)
    (twoAffineSocle : ∀ j : Fin 15,
      (DegreeTwoSixteenPairFiniteCatalogue.catalogue.twoAffine16 j).normalRegistry.QuotientSocleGeneratorFamily 2)
    (primitiveSocle : ∀ j : Fin 20,
      (DegreeTwoSixteenPairFiniteCatalogue.catalogue.primitive16 j).normalRegistry.QuotientSocleGeneratorFamily 2) :
    Catalogue.DegreeTwoSixteenOneFrameFiniteCatalogueData where
  zero16 j := .ofCertificates (zeroSocle j) (zero16 j)
  twoAffine16 j := .ofCertificates (twoAffineSocle j) (twoAffine16 j)
  primitive16 j := .ofCertificates (primitiveSocle j) (primitive16 j)

end PrimitiveAffineDegreeTwoSixteenOneFrameNaturalBounds
end SymmetricSubgroupAsymptotics

end
