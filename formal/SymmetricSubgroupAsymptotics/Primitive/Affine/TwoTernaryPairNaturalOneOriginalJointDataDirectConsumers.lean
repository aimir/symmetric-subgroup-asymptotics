import SymmetricSubgroupAsymptotics.Primitive.Affine.TwoTernaryPairNaturalOneOriginalJointData
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveDegreeSixActualNormalConsumers
import Mathlib.Tactic.FinCases
import SymmetricSubgroupAsymptotics.Primitive.Affine.OriginalSixPairNaturalJointDataDirectConsumers

/-! Isolated direct six-point and coarse twelve-point consumer route. Original records,
finite index sets and all certificate declarations are imported unchanged. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SymmetricSubgroupAsymptotics.TwoTernaryPairNaturalOneOriginalJointData

namespace DirectConsumers

open Non2UnipotentPrefixFiniteMenu

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer

open DegreeTwoTwelvePairFiniteCatalogue

open PrimitiveAffineDegreeTwoTwelveEvenTwoTernaryPairNaturalFamily

def row198Data (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PrimitiveSocleRawStructure.PublishedSimpleIndexBounds) :
    DegreeTwoTwelveFlexibleProfiles.Data row198Interface :=
  DegreeTwoTwelveFlexibleProfiles.Data.ofExact
    (_root_.SymmetricSubgroupAsymptotics.OriginalSixPairNaturalJointData.DirectConsumers.jointData socle catalogue row198Interface row198Frame
      row198Natural) (by decide +kernel)

def row241Data (socle : PublishedPrimitiveSocleDichotomyInput)
    (catalogue : PrimitiveSocleRawStructure.PublishedSimpleIndexBounds) :
    DegreeTwoTwelveFlexibleProfiles.Data row241Interface :=
  DegreeTwoTwelveFlexibleProfiles.Data.ofExact
    (_root_.SymmetricSubgroupAsymptotics.OriginalSixPairNaturalJointData.DirectConsumers.jointData socle catalogue row241Interface row241Frame
      PrimitiveAffineDegreeTwoTwelveFullKernelCyclicPairNaturalFamily.row241Natural) (by decide +kernel)

end DirectConsumers

end SymmetricSubgroupAsymptotics.TwoTernaryPairNaturalOneOriginalJointData

