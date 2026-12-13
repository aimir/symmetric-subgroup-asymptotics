import SymmetricSubgroupAsymptotics.Primitive.Affine.OriginalSixPairNaturalJointData
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveSixTwelveNormalConsumerFacts
import Mathlib.Tactic.FinCases
import SymmetricSubgroupAsymptotics.Pairs.SixPairTransitiveTopOriginalSoclesBoundedCatalogueReduced

/-! Isolated actual degree6/12 normal-consumer route. Original records,
finite index sets and all certificate declarations are imported unchanged. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SymmetricSubgroupAsymptotics.OriginalSixPairNaturalJointData

namespace BoundedCatalogueReduced

open Non2UnipotentPrefixFiniteMenu

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer

def jointData
    (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PrimitiveSixTwelveNormalConsumerFacts)
    (C : DegreeTwoPairTopFiniteInterface 12)
    (F : BinaryPairFrame C.top (Fin 6))
    [MulAction.IsPretransitive F.top.range (Fin 6)]
    (hnatural : UniformSubrepresentationGeneratorBound
      (permutationFunctionRepresentation (ZMod 2) C.top (Fin 12)) 1) :
    DegreeTwoTwelveJointFiniteRows.DegreeTwoTwelveJointFiniteRowData C 3 1 where
  topSocle := FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.ofQuotientBounds
    C.normalRegistry (fun N => by
      letI := N.2
      exact _root_.SymmetricSubgroupAsymptotics.SixPairTransitiveTopOriginalSocles.BoundedCatalogueReduced.quotientSocle socle catalogue F hnatural N.1)
  natural := hnatural

end BoundedCatalogueReduced

end SymmetricSubgroupAsymptotics.OriginalSixPairNaturalJointData

