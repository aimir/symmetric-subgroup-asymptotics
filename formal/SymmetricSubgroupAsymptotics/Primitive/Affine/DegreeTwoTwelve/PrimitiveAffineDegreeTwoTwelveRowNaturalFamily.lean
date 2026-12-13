import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveRowNaturalModule
import SymmetricSubgroupAsymptotics.Primitive.Affine.PermutationNaturalBoundPointEmbedding
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelvePairFiniteCatalogueRowsTo
import SymmetricSubgroupAsymptotics.GroupTheory.LiteralCyclicOrbitWitness
import SymmetricSubgroupAsymptotics.GroupTheory.DerivedGeneratorWords
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveRowAlgebraPolynomial
section

/-! The row5 module theorem also applies to the two original signed
dihedral tops containing its exact constant translation and signed
rotation. The rotation is the displayed product of two reflections. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwelveRow5NaturalFamily

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue

def row13Embedding : LiteralPermutationGeneratorEmbedding row5Generators Row13Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row13Generators 0, closureGenerators row13Generators 2,
    closureGenerators row13Generators 1 * (closureGenerators row13Generators 3)⁻¹]
  point_eq := by decide +kernel

def row15Embedding : LiteralPermutationGeneratorEmbedding row5Generators Row15Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row15Generators 0,
    closureGenerators row15Generators 1 * (closureGenerators row15Generators 2)⁻¹,
    closureGenerators row15Generators 3 * (closureGenerators row15Generators 2)⁻¹]
  point_eq := by decide +kernel

theorem row5Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row5Interface.top (Fin 12)) 1 :=
  PrimitiveAffineDegreeTwoTwelveRow5NaturalModule.natural

theorem row13Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row13Interface.top (Fin 12)) 1 :=
  row13Embedding.uniform row5Natural

theorem row15Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row15Interface.top (Fin 12)) 1 :=
  row15Embedding.uniform row5Natural

end PrimitiveAffineDegreeTwoTwelveRow5NaturalFamily
end SymmetricSubgroupAsymptotics

end

end

section

/-!
# Nine literal overgroups of the cyclic natural module in row 17

Each certificate displays a point chart and two words in the actual
target generators. The finite checks are the chart inverse identities
and the two generator identities on twelve points. Uniform natural-module
generation transfers through these inclusions; no quotient-socle property
is transferred.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu
namespace PrimitiveAffineImprimitiveBlockTransfer
namespace DegreeTwoTwelveRow17NaturalFamily

open DegreeTwoTwelvePairFiniteCatalogue

private def chart35 : Fin 12 ≃ Fin 12 where
  toFun := ![4, 1, 10, 3, 8, 9, 6, 7, 0, 5, 2, 11]
  invFun := ![8, 1, 10, 3, 0, 9, 6, 7, 4, 5, 2, 11]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def chart36 : Fin 12 ≃ Fin 12 where
  toFun := ![0, 9, 11, 2, 4, 1, 7, 10, 8, 5, 3, 6]
  invFun := ![0, 5, 3, 10, 4, 9, 11, 6, 8, 1, 7, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def chart73 : Fin 12 ≃ Fin 12 where
  toFun := ![7, 4, 5, 6, 3, 8, 1, 10, 11, 0, 9, 2]
  invFun := ![9, 6, 11, 4, 1, 2, 3, 0, 5, 10, 7, 8]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def chart177 : Fin 12 ≃ Fin 12 where
  toFun := ![2, 8, 1, 3, 10, 0, 9, 7, 6, 4, 5, 11]
  invFun := ![5, 2, 0, 3, 9, 10, 8, 7, 1, 6, 4, 11]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def chart178 : Fin 12 ≃ Fin 12 where
  toFun := ![10, 4, 5, 3, 6, 8, 1, 7, 2, 0, 9, 11]
  invFun := ![9, 6, 8, 3, 1, 2, 4, 7, 5, 10, 0, 11]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The commutator with the square of the block four-cycle isolates the
two opposite ternary translations used by row 17. -/
private def oppositeTranslation {G : Type} [Group G] (t c : G) : G :=
  t * c ^ 2 * t⁻¹ * (c ^ 2)⁻¹

def row35Embedding : LiteralPermutationGeneratorEmbedding row17Generators Row35Top where
  pointEquiv := chart35
  images := ![closureGenerators row35Generators 0,
    (closureGenerators row35Generators 1 * closureGenerators row35Generators 2) ^ 3]
  point_eq := by decide +kernel

def row36Embedding : LiteralPermutationGeneratorEmbedding row17Generators Row36Top where
  pointEquiv := chart36
  images := ![closureGenerators row36Generators 0 ^ 2 * closureGenerators row36Generators 1 *
      closureGenerators row36Generators 0 ^ 2 * (closureGenerators row36Generators 1)⁻¹,
    (closureGenerators row36Generators 1 * closureGenerators row36Generators 0 ^ 3) ^ 3]
  point_eq := by decide +kernel

def row73Embedding : LiteralPermutationGeneratorEmbedding row17Generators Row73Top where
  pointEquiv := chart73
  images := ![oppositeTranslation (closureGenerators row73Generators 0)
      (closureGenerators row73Generators 2),
    closureGenerators row73Generators 2]
  point_eq := by decide +kernel

def row118Embedding : LiteralPermutationGeneratorEmbedding row17Generators Row118Top where
  pointEquiv := chart73
  images := ![oppositeTranslation (closureGenerators row118Generators 0)
      (closureGenerators row118Generators 1 * closureGenerators row118Generators 3),
    closureGenerators row118Generators 1 * closureGenerators row118Generators 3]
  point_eq := by decide +kernel

def row121Embedding : LiteralPermutationGeneratorEmbedding row17Generators Row121Top where
  pointEquiv := chart73
  images := ![oppositeTranslation (closureGenerators row121Generators 0)
      (closureGenerators row121Generators 1 * closureGenerators row121Generators 3),
    closureGenerators row121Generators 1 * closureGenerators row121Generators 3]
  point_eq := by decide +kernel

def row177Embedding : LiteralPermutationGeneratorEmbedding row17Generators Row177Top where
  pointEquiv := chart177
  images := ![oppositeTranslation (closureGenerators row177Generators 0)
      ((closureGenerators row177Generators 1 * closureGenerators row177Generators 3) ^ 3),
    (closureGenerators row177Generators 1 * closureGenerators row177Generators 3) ^ 3]
  point_eq := by decide +kernel

def row178Embedding : LiteralPermutationGeneratorEmbedding row17Generators Row178Top where
  pointEquiv := chart178
  images := ![oppositeTranslation (closureGenerators row178Generators 0)
      ((closureGenerators row178Generators 1 * closureGenerators row178Generators 3) ^ 3),
    (closureGenerators row178Generators 1 * closureGenerators row178Generators 3) ^ 3]
  point_eq := by decide +kernel

def row200Embedding : LiteralPermutationGeneratorEmbedding row17Generators Row200Top where
  pointEquiv := chart35
  images := ![closureGenerators row200Generators 1,
    ((closureGenerators row200Generators 2 * closureGenerators row200Generators 1 *
      closureGenerators row200Generators 2 * (closureGenerators row200Generators 1)⁻¹ *
      (closureGenerators row200Generators 2)⁻¹) * closureGenerators row200Generators 3) ^ 3]
  point_eq := by decide +kernel

def row233Embedding : LiteralPermutationGeneratorEmbedding row17Generators Row233Top where
  pointEquiv := chart178
  images := ![oppositeTranslation (closureGenerators row233Generators 0)
      ((closureGenerators row233Generators 1 * closureGenerators row233Generators 3) ^ 3),
    (closureGenerators row233Generators 1 * closureGenerators row233Generators 3) ^ 3]
  point_eq := by decide +kernel

theorem row35Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row35Interface.top (Fin 12)) 1 :=
  row35Embedding.uniform PrimitiveAffineDegreeTwoTwelveRow17NaturalModule.natural

theorem row36Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row36Interface.top (Fin 12)) 1 :=
  row36Embedding.uniform PrimitiveAffineDegreeTwoTwelveRow17NaturalModule.natural

theorem row73Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row73Interface.top (Fin 12)) 1 :=
  row73Embedding.uniform PrimitiveAffineDegreeTwoTwelveRow17NaturalModule.natural

theorem row118Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row118Interface.top (Fin 12)) 1 :=
  row118Embedding.uniform PrimitiveAffineDegreeTwoTwelveRow17NaturalModule.natural

theorem row121Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row121Interface.top (Fin 12)) 1 :=
  row121Embedding.uniform PrimitiveAffineDegreeTwoTwelveRow17NaturalModule.natural

theorem row177Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row177Interface.top (Fin 12)) 1 :=
  row177Embedding.uniform PrimitiveAffineDegreeTwoTwelveRow17NaturalModule.natural

theorem row178Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row178Interface.top (Fin 12)) 1 :=
  row178Embedding.uniform PrimitiveAffineDegreeTwoTwelveRow17NaturalModule.natural

theorem row200Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row200Interface.top (Fin 12)) 1 :=
  row200Embedding.uniform PrimitiveAffineDegreeTwoTwelveRow17NaturalModule.natural

theorem row233Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row233Interface.top (Fin 12)) 1 :=
  row233Embedding.uniform PrimitiveAffineDegreeTwoTwelveRow17NaturalModule.natural

end DegreeTwoTwelveRow17NaturalFamily
end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end

end

section

/-! Eight literal natural-module fields share the row20 coefficient-action
proof. Two inclusions use original generators; five use the product of
three explicitly displayed conjugates. Every inclusion is checked on the
twelve original points and retains the source generator tuple. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu
namespace PrimitiveAffineImprimitiveBlockTransfer
namespace DegreeTwoTwelveRow20NaturalFamily

open DegreeTwoTwelvePairFiniteCatalogue

private def ternaryNorm {G : Type} [Group G] (t c : G) : G :=
  t * (c * t * c⁻¹) * (c ^ 2 * t * (c ^ 2)⁻¹)

theorem row20Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row20Interface.top (Fin 12)) 1 :=
  PrimitiveAffineDegreeTwoTwelveRow20NaturalModule.natural

def row43Embedding : LiteralPermutationGeneratorEmbedding row20Generators Row43Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row43Generators 0, closureGenerators row43Generators 1,
    closureGenerators row43Generators 2]
  point_eq := by decide +kernel

def row44Embedding : LiteralPermutationGeneratorEmbedding row20Generators Row44Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row44Generators 1, closureGenerators row44Generators 2,
    closureGenerators row44Generators 0]
  point_eq := by decide +kernel

def row164Embedding : LiteralPermutationGeneratorEmbedding row20Generators Row164Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row164Generators 2,
    ternaryNorm (closureGenerators row164Generators 1) (closureGenerators row164Generators 3) *
      (closureGenerators row164Generators 2)⁻¹,
    closureGenerators row164Generators 3]
  point_eq := by decide +kernel

def row204Embedding : LiteralPermutationGeneratorEmbedding row20Generators Row204Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row204Generators 2,
    ternaryNorm (closureGenerators row204Generators 1) (closureGenerators row204Generators 3) *
      (closureGenerators row204Generators 2)⁻¹,
    closureGenerators row204Generators 3]
  point_eq := by decide +kernel

def row205Embedding : LiteralPermutationGeneratorEmbedding row20Generators Row205Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row205Generators 2,
    ternaryNorm (closureGenerators row205Generators 1) (closureGenerators row205Generators 4) *
      (closureGenerators row205Generators 2)⁻¹,
    closureGenerators row205Generators 4]
  point_eq := by decide +kernel

def row206Embedding : LiteralPermutationGeneratorEmbedding row20Generators Row206Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row206Generators 2,
    ternaryNorm (closureGenerators row206Generators 1) (closureGenerators row206Generators 3) *
      (closureGenerators row206Generators 2)⁻¹,
    closureGenerators row206Generators 3]
  point_eq := by decide +kernel

def row239Embedding : LiteralPermutationGeneratorEmbedding row20Generators Row239Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row239Generators 2,
    ternaryNorm (closureGenerators row239Generators 1) (closureGenerators row239Generators 4) *
      (closureGenerators row239Generators 2)⁻¹,
    closureGenerators row239Generators 4]
  point_eq := by decide +kernel

theorem row43Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row43Interface.top (Fin 12)) 1 :=
  row43Embedding.uniform row20Natural

theorem row44Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row44Interface.top (Fin 12)) 1 :=
  row44Embedding.uniform row20Natural

theorem row164Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row164Interface.top (Fin 12)) 1 :=
  row164Embedding.uniform row20Natural

theorem row204Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row204Interface.top (Fin 12)) 1 :=
  row204Embedding.uniform row20Natural

theorem row205Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row205Interface.top (Fin 12)) 1 :=
  row205Embedding.uniform row20Natural

theorem row206Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row206Interface.top (Fin 12)) 1 :=
  row206Embedding.uniform row20Natural

theorem row239Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row239Interface.top (Fin 12)) 1 :=
  row239Embedding.uniform row20Natural

end DegreeTwoTwelveRow20NaturalFamily
end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end

end

section

/-!
# A local four-cycle and a three-block cycle in twelve original tops

The first row94 generator is the local cycle (2,5,8,11), and the second
cycles the three residue classes modulo 3. Their product is a twelve-cycle.
Eleven further literal tuples contain both generators unchanged, so the
same cyclic natural-module bound applies to their exact tops.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu
namespace PrimitiveAffineImprimitiveBlockTransfer
namespace DegreeTwoTwelveRow94NaturalFamily

open DegreeTwoTwelvePairFiniteCatalogue

def witness : LiteralCyclicOrbitWitness Row94Top 1 where
  element := closureGenerators row94Generators 0 * closureGenerators row94Generators 1
  representative := fun _ ↦ 0
  orbitIndex := fun _ ↦ 0
  exponent := ![0, 10, 5, 3, 1, 8, 6, 4, 11, 9, 7, 2]
  point_eq := by decide +kernel

theorem row94Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row94Interface.top (Fin 12)) 1 :=
  witness.uniform _

def row141Embedding : LiteralPermutationGeneratorEmbedding row94Generators Row141Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row141Generators 0, closureGenerators row141Generators 2]
  point_eq := by decide +kernel

def row150Embedding : LiteralPermutationGeneratorEmbedding row94Generators Row150Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row150Generators 0, closureGenerators row150Generators 1]
  point_eq := by decide +kernel

def row151Embedding : LiteralPermutationGeneratorEmbedding row94Generators Row151Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row151Generators 0, closureGenerators row151Generators 1]
  point_eq := by decide +kernel

def row185Embedding : LiteralPermutationGeneratorEmbedding row94Generators Row185Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row185Generators 0, closureGenerators row185Generators 2]
  point_eq := by decide +kernel

def row189Embedding : LiteralPermutationGeneratorEmbedding row94Generators Row189Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row189Generators 0, closureGenerators row189Generators 2]
  point_eq := by decide +kernel

def row221Embedding : LiteralPermutationGeneratorEmbedding row94Generators Row221Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row221Generators 0, closureGenerators row221Generators 2]
  point_eq := by decide +kernel

def row222Embedding : LiteralPermutationGeneratorEmbedding row94Generators Row222Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row222Generators 0, closureGenerators row222Generators 2]
  point_eq := by decide +kernel

def row225Embedding : LiteralPermutationGeneratorEmbedding row94Generators Row225Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row225Generators 0, closureGenerators row225Generators 2]
  point_eq := by decide +kernel

def row250Embedding : LiteralPermutationGeneratorEmbedding row94Generators Row250Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row250Generators 0, closureGenerators row250Generators 2]
  point_eq := by decide +kernel

def row292Embedding : LiteralPermutationGeneratorEmbedding row94Generators Row292Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row292Generators 0, closureGenerators row292Generators 2]
  point_eq := by decide +kernel

def row294Embedding : LiteralPermutationGeneratorEmbedding row94Generators Row294Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row294Generators 0, closureGenerators row294Generators 2]
  point_eq := by decide +kernel

theorem row141Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row141Interface.top (Fin 12)) 1 :=
  row141Embedding.uniform row94Natural

theorem row150Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row150Interface.top (Fin 12)) 1 :=
  row150Embedding.uniform row94Natural

theorem row151Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row151Interface.top (Fin 12)) 1 :=
  row151Embedding.uniform row94Natural

theorem row185Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row185Interface.top (Fin 12)) 1 :=
  row185Embedding.uniform row94Natural

theorem row189Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row189Interface.top (Fin 12)) 1 :=
  row189Embedding.uniform row94Natural

theorem row221Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row221Interface.top (Fin 12)) 1 :=
  row221Embedding.uniform row94Natural

theorem row222Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row222Interface.top (Fin 12)) 1 :=
  row222Embedding.uniform row94Natural

theorem row225Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row225Interface.top (Fin 12)) 1 :=
  row225Embedding.uniform row94Natural

theorem row250Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row250Interface.top (Fin 12)) 1 :=
  row250Embedding.uniform row94Natural

theorem row292Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row292Interface.top (Fin 12)) 1 :=
  row292Embedding.uniform row94Natural

theorem row294Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row294Interface.top (Fin 12)) 1 :=
  row294Embedding.uniform row94Natural

end DegreeTwoTwelveRow94NaturalFamily
end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end

end

section

/-! Three exact embeddings of the augmentation/A4 root action. The
single-block translation in rows194 and234 supplies the root translation
as the product of its first three block conjugates. Only natural-module
bounds, not quotient-socle statements, are transported by these maps. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwelveRow133NaturalFamily

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue

def row176Embedding : LiteralPermutationGeneratorEmbedding row133Generators Row176Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row176Generators 0, closureGenerators row176Generators 2,
    closureGenerators row176Generators 3]
  point_eq := by decide +kernel

def row194Translation : Row194Top :=
  let t := closureGenerators row194Generators 0
  let s := closureGenerators row194Generators 1
  t * (s * t * s⁻¹) * (s ^ 2 * t * (s ^ 2)⁻¹)

def row194Embedding : LiteralPermutationGeneratorEmbedding row133Generators Row194Top where
  pointEquiv := Equiv.refl _
  images := ![row194Translation, closureGenerators row194Generators 1,
    closureGenerators row194Generators 2]
  point_eq := by decide +kernel

def row234Translation : Row234Top :=
  let t := closureGenerators row234Generators 0
  let s := closureGenerators row234Generators 2
  t * (s * t * s⁻¹) * (s ^ 2 * t * (s ^ 2)⁻¹)

def row234Embedding : LiteralPermutationGeneratorEmbedding row133Generators Row234Top where
  pointEquiv := Equiv.refl _
  images := ![row234Translation, closureGenerators row234Generators 2,
    closureGenerators row234Generators 3]
  point_eq := by decide +kernel

theorem row133Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row133Interface.top (Fin 12)) 1 :=
  PrimitiveAffineDegreeTwoTwelveRow133NaturalModule.natural

theorem row176Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row176Interface.top (Fin 12)) 1 :=
  row176Embedding.uniform row133Natural

theorem row194Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row194Interface.top (Fin 12)) 1 :=
  row194Embedding.uniform row133Natural

theorem row234Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row234Interface.top (Fin 12)) 1 :=
  row234Embedding.uniform row133Natural

end PrimitiveAffineDegreeTwoTwelveRow133NaturalFamily
end SymmetricSubgroupAsymptotics

end

end

section

/-! The local alternating four-point action and three-block cycle of
row265 occur unchanged in seven further original tuples. The cyclic
group-algebra operator therefore supplies all eight natural fields. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu
namespace PrimitiveAffineImprimitiveBlockTransfer
namespace DegreeTwoTwelveRow265NaturalFamily

open DegreeTwoTwelvePairFiniteCatalogue

theorem row265Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row265Interface.top (Fin 12)) 1 :=
  PrimitiveAffineDegreeTwoTwelveRow265AlgebraPolynomial.natural

def row273Embedding : LiteralPermutationGeneratorEmbedding row265Generators Row273Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row273Generators 0, closureGenerators row273Generators 1,
    closureGenerators row273Generators 3]
  point_eq := by decide +kernel

def row275Embedding : LiteralPermutationGeneratorEmbedding row265Generators Row275Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row275Generators 0, closureGenerators row275Generators 1,
    closureGenerators row275Generators 2]
  point_eq := by decide +kernel

def row276Embedding : LiteralPermutationGeneratorEmbedding row265Generators Row276Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row276Generators 0, closureGenerators row276Generators 1,
    closureGenerators row276Generators 2]
  point_eq := by decide +kernel

def row283Embedding : LiteralPermutationGeneratorEmbedding row265Generators Row283Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row283Generators 0, closureGenerators row283Generators 1,
    closureGenerators row283Generators 3]
  point_eq := by decide +kernel

def row284Embedding : LiteralPermutationGeneratorEmbedding row265Generators Row284Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row284Generators 0, closureGenerators row284Generators 1,
    closureGenerators row284Generators 3]
  point_eq := by decide +kernel

def row290Embedding : LiteralPermutationGeneratorEmbedding row265Generators Row290Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row290Generators 0, closureGenerators row290Generators 1,
    closureGenerators row290Generators 3]
  point_eq := by decide +kernel

def row291Embedding : LiteralPermutationGeneratorEmbedding row265Generators Row291Top where
  pointEquiv := Equiv.refl _
  images := ![closureGenerators row291Generators 0, closureGenerators row291Generators 1,
    closureGenerators row291Generators 3]
  point_eq := by decide +kernel

theorem row273Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row273Interface.top (Fin 12)) 1 :=
  row273Embedding.uniform row265Natural

theorem row275Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row275Interface.top (Fin 12)) 1 :=
  row275Embedding.uniform row265Natural

theorem row276Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row276Interface.top (Fin 12)) 1 :=
  row276Embedding.uniform row265Natural

theorem row283Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row283Interface.top (Fin 12)) 1 :=
  row283Embedding.uniform row265Natural

theorem row284Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row284Interface.top (Fin 12)) 1 :=
  row284Embedding.uniform row265Natural

theorem row290Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row290Interface.top (Fin 12)) 1 :=
  row290Embedding.uniform row265Natural

theorem row291Natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row291Interface.top (Fin 12)) 1 :=
  row291Embedding.uniform row265Natural

end DegreeTwoTwelveRow265NaturalFamily
end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end

end
