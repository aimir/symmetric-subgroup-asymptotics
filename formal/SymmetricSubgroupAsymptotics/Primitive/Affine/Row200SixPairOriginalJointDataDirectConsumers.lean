import SymmetricSubgroupAsymptotics.Primitive.Affine.Row200SixPairOriginalJointData
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveDegreeSixActualNormalConsumers
import Mathlib.Tactic.FinCases
import SymmetricSubgroupAsymptotics.Primitive.Affine.OriginalSixPairNaturalJointDataDirectConsumers

/-! Isolated direct six-point and coarse twelve-point consumer route. Original records,
finite index sets and all certificate declarations are imported unchanged. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SymmetricSubgroupAsymptotics.Row200SixPairOriginalJointData

namespace DirectConsumers

open Non2UnipotentPrefixFiniteMenu

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer

open DegreeTwoTwelvePairFiniteCatalogue

def flexibleData (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PrimitiveSocleRawStructure.PublishedSimpleIndexBounds) :
    DegreeTwoTwelveFlexibleProfiles.Data row200Interface :=
  DegreeTwoTwelveFlexibleProfiles.Data.ofExact
    (_root_.SymmetricSubgroupAsymptotics.OriginalSixPairNaturalJointData.DirectConsumers.jointData socle catalogue row200Interface pairFrame
      DegreeTwoTwelveRow17NaturalFamily.row200Natural) (by decide +kernel)

end DirectConsumers

end SymmetricSubgroupAsymptotics.Row200SixPairOriginalJointData

