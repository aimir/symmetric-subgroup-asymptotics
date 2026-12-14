import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelvePrimitiveFinalPublishedSocles
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveFlexibleProfiles
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveFiveCycleNaturalFamily
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveFiveCyclePairNaturalFamily
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveFiveCycleWordNaturalFamily
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelvePairedFiveCycleCentralFlipNaturalFamily
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveTwoGeneratorNaturalFamily

/-! Fifteen original joint packages at capacity two for their actual
primitive pair-image socles. Each keeps its original natural bound.
The two explicit parameters are existing final published inputs. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
namespace DegreeTwoTwelvePrimitiveFinalPublishedFinitePackages

open DegreeTwoTwelvePairFiniteCatalogue DegreeTwoTwelveJointFiniteRows

/-- Original row33, index32, joint; historical (1,2). -/
def row33At2 (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveJointFiniteRowData row33Interface 2 2 where
  topSocle := PrimitiveAffineDegreeTwoTwelvePrimitiveFinalPublishedSocles.row33AtTwo_family socle catalogue
  natural := PrimitiveAffineDegreeTwoTwelveTwoGeneratorNaturalFamily.row33Natural

noncomputable def row33At2Data (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveFlexibleProfiles.Data row33Interface :=
  .ofExact (row33At2 socle catalogue) (by decide +kernel)

/-- Original row75, index74, joint; historical (1,2). -/
def row75At2 (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveJointFiniteRowData row75Interface 2 2 where
  topSocle := PrimitiveAffineDegreeTwoTwelvePrimitiveFinalPublishedSocles.row75AtTwo_family socle catalogue
  natural := PrimitiveAffineDegreeTwoTwelveTwoGeneratorNaturalFamily.row75Natural

noncomputable def row75At2Data (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveFlexibleProfiles.Data row75Interface :=
  .ofExact (row75At2 socle catalogue) (by decide +kernel)

/-- Original row76, index75, joint; historical (1,2). -/
def row76At2 (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveJointFiniteRowData row76Interface 2 2 where
  topSocle := PrimitiveAffineDegreeTwoTwelvePrimitiveFinalPublishedSocles.row76AtTwo_family socle catalogue
  natural := PrimitiveAffineDegreeTwoTwelveTwoGeneratorNaturalFamily.row76Natural

noncomputable def row76At2Data (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveFlexibleProfiles.Data row76Interface :=
  .ofExact (row76At2 socle catalogue) (by decide +kernel)

/-- Original row123, index122, joint; historical (2,2). -/
def row123At2 (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveJointFiniteRowData row123Interface 2 2 where
  topSocle := PrimitiveAffineDegreeTwoTwelvePrimitiveFinalPublishedSocles.row123AtTwo_family socle catalogue
  natural := PrimitiveAffineDegreeTwoTwelveTwoGeneratorNaturalFamily.row123Natural

noncomputable def row123At2Data (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveFlexibleProfiles.Data row123Interface :=
  .ofExact (row123At2 socle catalogue) (by decide +kernel)

/-- Original row124, index123, joint; historical (1,1). -/
def row124At2 (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveJointFiniteRowData row124Interface 2 1 where
  topSocle := PrimitiveAffineDegreeTwoTwelvePrimitiveFinalPublishedSocles.row124AtTwo_family socle catalogue
  natural := SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoTwelvePairedFiveCycleCentralFlipNaturalFamily.row124Natural

noncomputable def row124At2Data (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveFlexibleProfiles.Data row124Interface :=
  .ofExact (row124At2 socle catalogue) (by decide +kernel)

/-- Original row180, index179, joint; historical (1,2). -/
def row180At2 (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveJointFiniteRowData row180Interface 2 2 where
  topSocle := PrimitiveAffineDegreeTwoTwelvePrimitiveFinalPublishedSocles.row180AtTwo_family socle catalogue
  natural := PrimitiveAffineDegreeTwoTwelveFiveCycleNaturalFamily.row180Natural

noncomputable def row180At2Data (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveFlexibleProfiles.Data row180Interface :=
  .ofExact (row180At2 socle catalogue) (by decide +kernel)

/-- Original row183, index182, joint; historical (1,2). -/
def row183At2 (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveJointFiniteRowData row183Interface 2 2 where
  topSocle := PrimitiveAffineDegreeTwoTwelvePrimitiveFinalPublishedSocles.row183AtTwo_family socle catalogue
  natural := PrimitiveAffineDegreeTwoTwelveTwoGeneratorNaturalFamily.row183Natural

noncomputable def row183At2Data (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveFlexibleProfiles.Data row183Interface :=
  .ofExact (row183At2 socle catalogue) (by decide +kernel)

/-- Original row230, index229, joint; historical (1,2). -/
def row230At2 (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveJointFiniteRowData row230Interface 2 2 where
  topSocle := PrimitiveAffineDegreeTwoTwelvePrimitiveFinalPublishedSocles.row230AtTwo_family socle catalogue
  natural := PrimitiveAffineDegreeTwoTwelveTwoGeneratorNaturalFamily.row230Natural

noncomputable def row230At2Data (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveFlexibleProfiles.Data row230Interface :=
  .ofExact (row230At2 socle catalogue) (by decide +kernel)

/-- Original row255, index254, joint; historical (1,1). -/
def row255At2 (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveJointFiniteRowData row255Interface 2 1 where
  topSocle := PrimitiveAffineDegreeTwoTwelvePrimitiveFinalPublishedSocles.row255AtTwo_family socle catalogue
  natural := SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoTwelveFiveCyclePairNaturalFamily.row255Natural

noncomputable def row255At2Data (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveFlexibleProfiles.Data row255Interface :=
  .ofExact (row255At2 socle catalogue) (by decide +kernel)

/-- Original row256, index255, joint; historical (1,1). -/
def row256At2 (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveJointFiniteRowData row256Interface 2 1 where
  topSocle := PrimitiveAffineDegreeTwoTwelvePrimitiveFinalPublishedSocles.row256AtTwo_family socle catalogue
  natural := SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoTwelveFiveCyclePairNaturalFamily.row256Natural

noncomputable def row256At2Data (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveFlexibleProfiles.Data row256Interface :=
  .ofExact (row256At2 socle catalogue) (by decide +kernel)

/-- Original row257, index256, joint; historical (1,2). -/
def row257At2 (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveJointFiniteRowData row257Interface 2 2 where
  topSocle := PrimitiveAffineDegreeTwoTwelvePrimitiveFinalPublishedSocles.row257AtTwo_family socle catalogue
  natural := PrimitiveAffineDegreeTwoTwelveTwoGeneratorNaturalFamily.row257Natural

noncomputable def row257At2Data (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveFlexibleProfiles.Data row257Interface :=
  .ofExact (row257At2 socle catalogue) (by decide +kernel)

/-- Original row270, index269, joint; historical (2,1). -/
def row270At2 (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveJointFiniteRowData row270Interface 2 1 where
  topSocle := PrimitiveAffineDegreeTwoTwelvePrimitiveFinalPublishedSocles.row270AtTwo_family socle catalogue
  natural := SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoTwelveFiveCyclePairNaturalFamily.row270Natural

noncomputable def row270At2Data (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveFlexibleProfiles.Data row270Interface :=
  .ofExact (row270At2 socle catalogue) (by decide +kernel)

/-- Original row277, index276, joint; historical (1,2). -/
def row277At2 (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveJointFiniteRowData row277Interface 2 2 where
  topSocle := PrimitiveAffineDegreeTwoTwelvePrimitiveFinalPublishedSocles.row277AtTwo_family socle catalogue
  natural := PrimitiveAffineDegreeTwoTwelveTwoGeneratorNaturalFamily.row277Natural

noncomputable def row277At2Data (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveFlexibleProfiles.Data row277Interface :=
  .ofExact (row277At2 socle catalogue) (by decide +kernel)

/-- Original row286, index285, joint; historical (1,1). -/
def row286At2 (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveJointFiniteRowData row286Interface 2 1 where
  topSocle := PrimitiveAffineDegreeTwoTwelvePrimitiveFinalPublishedSocles.row286AtTwo_family socle catalogue
  natural := SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoTwelveFiveCycleWordNaturalFamily.row286Natural

noncomputable def row286At2Data (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveFlexibleProfiles.Data row286Interface :=
  .ofExact (row286At2 socle catalogue) (by decide +kernel)

/-- Original row287, index286, joint; historical (1,1). -/
def row287At2 (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveJointFiniteRowData row287Interface 2 1 where
  topSocle := PrimitiveAffineDegreeTwoTwelvePrimitiveFinalPublishedSocles.row287AtTwo_family socle catalogue
  natural := SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoTwelveFiveCyclePairNaturalFamily.row287Natural

noncomputable def row287At2Data (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PublishedBoundedPrimitiveCatalogueCorrespondence) :
    DegreeTwoTwelveFlexibleProfiles.Data row287Interface :=
  .ofExact (row287At2 socle catalogue) (by decide +kernel)

end DegreeTwoTwelvePrimitiveFinalPublishedFinitePackages
end Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
end SymmetricSubgroupAsymptotics

end
