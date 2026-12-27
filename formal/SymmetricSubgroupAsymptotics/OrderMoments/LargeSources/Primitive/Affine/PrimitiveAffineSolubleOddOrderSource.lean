
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineSolubleOddOrderSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7OrdinaryNumericalInstances
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure

/-!
# Weighted sources: `PrimitiveAffineSolubleOddOrderSource`

The weighted large residual sector needs the classification sources of `PrimitiveAffineSolubleOddOrderSource`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineSolubleOddOrderSource`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineSolubleOddOrderSource`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace PrimitiveAffineProfile
open _root_.SymmetricSubgroupAsymptotics.PrimitiveAffineProfile
variable {L : Type} [Group L] [MulAction L (Fin 49)] [Finite L]
  [FaithfulSMul L (Fin 49)]
end PrimitiveAffineProfile
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PrimitiveAffineCyclicSource.toRankTailOwnerSource PrimitiveAffineDimensionOrderTailSource.toRankTailOwnerSource PrimitiveAffineMediumOddSource.primitiveAffineMediumOdd_rankTailOwnerSourceData PrimitiveAffineMediumOddSource.source121 PrimitiveAffineMediumOddSource.source125 PrimitiveAffineMediumOddSource.source169 PrimitiveAffineMediumOddSource.source243 PrimitiveAffineMediumOddSource.source289 PrimitiveAffineOrderTailSource.toRankTailOwnerSource PrimitiveAffineSolubleOddOrderSource.toRankTailOwnerSource PrimitiveAffineSolubleSource.toRankTailOwnerSource preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop primitiveAffineEvenSoluble_rankTailOwnerSourceData
namespace PrimitiveAffineSolubleOddOrderSource
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineSolubleOddOrderSource hiding toRankTailOwnerSource
variable {w : ℕ} {U : PreE7NonPairActionClass w}
noncomputable def toRankTailOwnerSource
    (P : PrimitiveAffineProfile (preE7NonPairAction w U) (Fin w))
    (hw : 27 ≤ w) (hw1024 : w < 1024)
    (hprimitive : MulAction.IsPreprimitive
      (preE7NonPairAction w U) (Fin w))
    (x : Fin w) (D : SolubleDerivedLength (P.complement x))
    (hgen : PermutationSubgroupGeneratorBound)
    {q : ℕ} (hq : 3 ≤ q) (horder : Nat.card (P.complement x) ≤ q)
    (hqBound : q ≤ 2 ^ ((Nat.log 2 w + 1) ^ 2))
    (hwindow : tailSlope q ≤ preE7CharacterWindow w) :
    PreE7RankTailOwnerSourceData w U :=
  .ordinary .saprim (.small
    (numericalData P hw hw1024 hprimitive x D hgen hq horder hqBound hwindow))

end PrimitiveAffineSolubleOddOrderSource
namespace PrimitiveAffineSolubleOddExceptionalSource
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineSolubleOddExceptionalSource
end PrimitiveAffineSolubleOddExceptionalSource
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
