import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveRows17And19ImageSocles
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveRowNaturalModule
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveJointFiniteRows
import SymmetricSubgroupAsymptotics.GroupTheory.LiteralCyclicOrbitWitness
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveRow72Projection
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveRow131QuotientSocles
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveRow72PolynomialFamily
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveRow94WreathModel
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveRowNaturalFamily
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveRow131CyclicFamily
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveRowAugmentationSocles
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveRow207Socles
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveTwistedAlternatingNaturalFamily
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveFlexibleProfiles
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveRow233ScalarSocles
section

/-! The complete original-quotient row-17 package. The original top's
socle bound comes from its exact affine image; its natural module is
uniformly cyclic by the literal matrix units and algebra projector. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu
namespace PrimitiveAffineImprimitiveBlockTransfer
namespace DegreeTwoTwelveRow17FinitePackage

open DegreeTwoTwelvePairFiniteCatalogue
open DegreeTwoTwelveJointFiniteRows

def finiteData : DegreeTwoTwelveJointFiniteRowData row17Interface 1 1 where
  topSocle := PrimitiveAffineDegreeTwoTwelveRows17And19ImageSocles.row17TopSocle
  natural := PrimitiveAffineDegreeTwoTwelveRow17NaturalModule.natural

def resolvedRow (hZmud : ZmudFaithfulCharacterTupleInput)
    (lit : PreE7CharacterLiterature) {p : PreE7PairActionClass 12}
    (R : DegreeTwoPairTopRealization (catalogue.row (16 : Fin 301)).finite p) :
    DegreeTwoPairTopResolvedRow (catalogue.row (16 : Fin 301)).finite
      (catalogue.row (16 : Fin 301)).expectedProfiles p := by
  let lift := finiteData.liftConclusion hZmud lit (by decide +kernel) R
  exact .relative lift rfl (degreeTwoTwelvePairRelativeNumerics lift.lift)

end DegreeTwoTwelveRow17FinitePackage
end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end

end

section

/-! The complete original-quotient row-19 package. Its actual translation
times four-cycle is a twelve-cycle, and its top is an explicit epi image
of the row-131 affine model. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu
namespace PrimitiveAffineImprimitiveBlockTransfer
namespace DegreeTwoTwelveRow19FinitePackage

open DegreeTwoTwelvePairFiniteCatalogue
open DegreeTwoTwelveJointFiniteRows

def first : Row19Top :=
  ⟨row19Generators 0, Subgroup.subset_closure (Set.mem_range_self 0)⟩

def second : Row19Top :=
  ⟨row19Generators 1, Subgroup.subset_closure (Set.mem_range_self 1)⟩

def witness : LiteralCyclicOrbitWitness Row19Top 1 where
  element := first * second
  representative := fun _ ↦ 0
  orbitIndex := fun _ ↦ 0
  exponent := ![0, 7, 10, 5, 8, 3, 6, 1, 4, 11, 2, 9]
  point_eq := by decide +kernel

theorem natural : UniformSubrepresentationGeneratorBound
    (permutationFunctionRepresentation (ZMod 2) row19Interface.top (Fin 12)) 1 :=
  witness.uniform _

def finiteData : DegreeTwoTwelveJointFiniteRowData row19Interface 1 1 where
  topSocle := PrimitiveAffineDegreeTwoTwelveRows17And19ImageSocles.row19TopSocle
  natural := natural

def resolvedRow (hZmud : ZmudFaithfulCharacterTupleInput)
    (lit : PreE7CharacterLiterature) {p : PreE7PairActionClass 12}
    (R : DegreeTwoPairTopRealization (catalogue.row (18 : Fin 301)).finite p) :
    DegreeTwoPairTopResolvedRow (catalogue.row (18 : Fin 301)).finite
      (catalogue.row (18 : Fin 301)).expectedProfiles p := by
  let lift := finiteData.liftConclusion hZmud lit (by decide +kernel) R
  exact .relative lift rfl (degreeTwoTwelvePairRelativeNumerics lift.lift)

end DegreeTwoTwelveRow19FinitePackage
end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end

end

section

/-! Row 72 inherits all original quotient-socle bounds through its explicit
surjective map from row 131; its natural bound is the checked polynomial witness. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu
namespace PrimitiveAffineImprimitiveBlockTransfer
namespace DegreeTwoTwelveRow72FinitePackage

open DegreeTwoTwelvePairFiniteCatalogue
open DegreeTwoTwelveJointFiniteRows

theorem socle_of_surjective {Q : Type} [Group Q]
    (pi : Row72Top →* Q) (hpi : Function.Surjective pi) :
    SocleNormalGeneratorBound Q 1 :=
  PrimitiveAffineDegreeTwoTwelveRow131AffineModel.socle_of_surjective
    (pi.comp PrimitiveAffineDegreeTwoTwelveRow72Projection.originalTopMap)
    (hpi.comp PrimitiveAffineDegreeTwoTwelveRow72Projection.originalTopMap_surjective)

theorem quotientSocle (N : Subgroup Row72Top) [N.Normal] :
    SocleNormalGeneratorBound (Row72Top ⧸ N) 1 :=
  socle_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

def topSocle : row72Interface.normalRegistry.QuotientSocleGeneratorFamily 1 :=
  .ofQuotientBounds _ (fun N ↦ by
    letI := N.2
    exact quotientSocle N.1)

def finiteData : DegreeTwoTwelveJointFiniteRowData row72Interface 1 1 where
  topSocle := topSocle
  natural := DegreeTwoTwelveRow72PolynomialFamily.row72Natural

def resolvedRow (hZmud : ZmudFaithfulCharacterTupleInput)
    (lit : PreE7CharacterLiterature) {p : PreE7PairActionClass 12}
    (R : DegreeTwoPairTopRealization (catalogue.row (71 : Fin 301)).finite p) :
    DegreeTwoPairTopResolvedRow (catalogue.row (71 : Fin 301)).finite
      (catalogue.row (71 : Fin 301)).expectedProfiles p := by
  let lift := finiteData.liftConclusion hZmud lit (by decide +kernel) R
  exact .relative lift rfl (degreeTwoTwelvePairRelativeNumerics lift.lift)

end DegreeTwoTwelveRow72FinitePackage
end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end

end

section

/-! The exact row94 quotient-socle bound one and the previously checked
natural-module bound one form its original joint finite package. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu
namespace PrimitiveAffineImprimitiveBlockTransfer
namespace DegreeTwoTwelveRow94FinitePackage

open DegreeTwoTwelvePairFiniteCatalogue DegreeTwoTwelveJointFiniteRows

def finiteData : DegreeTwoTwelveJointFiniteRowData row94Interface 1 1 where
  topSocle := PrimitiveAffineDegreeTwoTwelveRow94WreathModel.topSocle
  natural := DegreeTwoTwelveRow94NaturalFamily.row94Natural

def resolvedRow (hZmud : ZmudFaithfulCharacterTupleInput)
    (lit : PreE7CharacterLiterature) {p : PreE7PairActionClass 12}
    (R : DegreeTwoPairTopRealization (catalogue.row (93 : Fin 301)).finite p) :
    DegreeTwoPairTopResolvedRow (catalogue.row (93 : Fin 301)).finite
      (catalogue.row (93 : Fin 301)).expectedProfiles p := by
  let lift := finiteData.liftConclusion hZmud lit (by decide +kernel) R
  exact .relative lift rfl (degreeTwoTwelvePairRelativeNumerics lift.lift)

end DegreeTwoTwelveRow94FinitePackage
end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end

end

section

/-! The complete original-quotient joint package for literal row 131. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu
namespace PrimitiveAffineImprimitiveBlockTransfer
namespace DegreeTwoTwelveRow131FinitePackage

open DegreeTwoTwelvePairFiniteCatalogue
open DegreeTwoTwelveJointFiniteRows

def finiteData : DegreeTwoTwelveJointFiniteRowData row131Interface 1 1 where
  topSocle := PrimitiveAffineDegreeTwoTwelveRow131AffineModel.topSocle
  natural := DegreeTwoTwelveRow131CyclicFamily.row131Natural

def resolvedRow (hZmud : ZmudFaithfulCharacterTupleInput)
    (lit : PreE7CharacterLiterature) {p : PreE7PairActionClass 12}
    (R : DegreeTwoPairTopRealization (catalogue.row (130 : Fin 301)).finite p) :
    DegreeTwoPairTopResolvedRow (catalogue.row (130 : Fin 301)).finite
      (catalogue.row (130 : Fin 301)).expectedProfiles p := by
  let lift := finiteData.liftConclusion hZmud lit (by decide +kernel) R
  exact .relative lift rfl (degreeTwoTwelvePairRelativeNumerics lift.lift)

end DegreeTwoTwelveRow131FinitePackage
end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end

end

section

/-! The original row176 package retains its one-character socle bound
and its one-generator natural-module bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu
namespace PrimitiveAffineImprimitiveBlockTransfer
namespace DegreeTwoTwelveRow176FinitePackage

open DegreeTwoTwelvePairFiniteCatalogue DegreeTwoTwelveJointFiniteRows

def finitePackage : DegreeTwoTwelveJointFiniteRowData row176Interface 1 1 where
  topSocle := PrimitiveAffineDegreeTwoTwelveRow176AugmentationSocles.family
  natural := PrimitiveAffineDegreeTwoTwelveRow133NaturalFamily.row176Natural

def resolved (hZmud : ZmudFaithfulCharacterTupleInput)
    (lit : PreE7CharacterLiterature) {p : PreE7PairActionClass 12}
    (R : DegreeTwoPairTopRealization (catalogue.row (175 : Fin 301)).finite p) :
    DegreeTwoPairTopResolvedRow (catalogue.row (175 : Fin 301)).finite
      (catalogue.row (175 : Fin 301)).expectedProfiles p := by
  let lift := finitePackage.liftConclusion hZmud lit (by decide +kernel) R
  exact .relative lift rfl (degreeTwoTwelvePairRelativeNumerics lift.lift)

end DegreeTwoTwelveRow176FinitePackage
end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end

end

section

/-! Original row207 alternate (3,1) package from its actual dihedral18 image. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoTwelveRow207FinitePackage
open Non2UnipotentPrefixFiniteMenu Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue

def row207AtThree : DegreeTwoTwelveFlexibleProfiles.Data row207Interface where
  kappa := 3
  sectionCap := 1
  parameters := by decide +kernel
  finite := { topSocle := PrimitiveAffineDegreeTwoTwelveRow207Socles.family
              natural := PrimitiveAffineDegreeTwoTwelveTwistedAlternatingNaturalFamily.row207Natural }

def row207AtThreeResolved (hZmud : ZmudFaithfulCharacterTupleInput)
    (lit : PreE7CharacterLiterature) {p : PreE7PairActionClass 12}
    (R : DegreeTwoPairTopRealization (catalogue.row (206 : Fin 301)).finite p) :
    DegreeTwoPairTopResolvedRow (catalogue.row (206 : Fin 301)).finite
      (catalogue.row (206 : Fin 301)).expectedProfiles p :=
  row207AtThree.resolvedRow hZmud lit _ R

end SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoTwelveRow207FinitePackage

end

end

section

/-! The original row233 package retains κ2 and natural capacity1. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu
namespace PrimitiveAffineImprimitiveBlockTransfer
namespace DegreeTwoTwelveRow233FinitePackage

open DegreeTwoTwelvePairFiniteCatalogue DegreeTwoTwelveJointFiniteRows

def finitePackage : DegreeTwoTwelveJointFiniteRowData row233Interface 2 1 where
  topSocle := PrimitiveAffineDegreeTwoTwelveRow233ScalarSocles.family
  natural := DegreeTwoTwelveRow17NaturalFamily.row233Natural

def resolved (hZmud : ZmudFaithfulCharacterTupleInput)
    (lit : PreE7CharacterLiterature) {p : PreE7PairActionClass 12}
    (R : DegreeTwoPairTopRealization (catalogue.row (232 : Fin 301)).finite p) :
    DegreeTwoPairTopResolvedRow (catalogue.row (232 : Fin 301)).finite
      (catalogue.row (232 : Fin 301)).expectedProfiles p := by
  let lift := finitePackage.liftConclusion hZmud lit (by decide +kernel) R
  exact .relative lift rfl (degreeTwoTwelvePairRelativeNumerics lift.lift)

end DegreeTwoTwelveRow233FinitePackage
end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end

end
