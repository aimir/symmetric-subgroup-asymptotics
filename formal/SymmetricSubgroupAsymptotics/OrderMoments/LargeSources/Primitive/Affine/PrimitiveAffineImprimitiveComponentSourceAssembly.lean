
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineImprimitiveComponentSourceAssembly
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.PrimitiveAffineImprimitiveComponentTransfer
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.PrimitiveAffineTranslationLayerSource

/-!
# Weighted sources: `PrimitiveAffineImprimitiveComponentSourceAssembly`

The weighted large residual sector needs the classification sources of `PrimitiveAffineImprimitiveComponentSourceAssembly`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineImprimitiveComponentSourceAssembly`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineImprimitiveComponentSourceAssembly`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PrimitiveAffineCyclicSource.toRankTailOwnerSource PrimitiveAffineDegreeNineCentralSource.toRankTailOwnerSource PrimitiveAffineDegreeTwentyFiveCentralSource.toRankTailOwnerSource PrimitiveAffineDimensionOrderTailSource.toRankTailOwnerSource PrimitiveAffineImprimitiveBlockTransfer.ComponentSource PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData.consume PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData.residualSource PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData.source PrimitiveAffineImprimitiveBlockTransfer.degreeFiveFourTranslationSource PrimitiveAffineImprimitiveBlockTransfer.degreeThreeEightTranslationSource PrimitiveAffineImprimitiveBlockTransfer.translationLayerSource PrimitiveAffineMediumOddSource.primitiveAffineMediumOdd_rankTailOwnerSourceData PrimitiveAffineMediumOddSource.source121 PrimitiveAffineMediumOddSource.source125 PrimitiveAffineMediumOddSource.source169 PrimitiveAffineMediumOddSource.source243 PrimitiveAffineMediumOddSource.source289 PrimitiveAffineNonsolubleSource.rankTailOwnerSourceDataOfMargin PrimitiveAffineOrderTailSource.toRankTailOwnerSource PrimitiveAffinePrimeDegreeSource.cyclicOwner PrimitiveAffineSolubleOddOrderSource.toRankTailOwnerSource PrimitiveAffineSolubleSource.toRankTailOwnerSource RelativeCompleteSourceEnvelope.toRankTailSourceOrYonedaTopOfMargin preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop primitiveAffineEvenSoluble_rankTailOwnerSourceData primitiveAffineLarge_rankTailOwnerSourceData primitiveAffinePrimeDegree_rankTailOwnerSourceData primitiveAffineSolubleSmallCentral_rankTailOwnerSourceData
namespace PrimitiveAffineImprimitiveBlockTransfer
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer hiding ComponentSource PreE7PrimitiveAffineExceptionalCellConsumerData PreE7PrimitiveAffineExceptionalCellConsumerData.consume PreE7PrimitiveAffineExceptionalCellConsumerData.residualSource PreE7PrimitiveAffineImprimitiveComponentSourceData PreE7PrimitiveAffineImprimitiveComponentSourceData.source degreeFiveFourTranslationSource degreeThreeEightTranslationSource translationLayerSource
/-- The exact residual affine-frame obligation left by the numerical
capacity exhaustion and the direct translation stops. This is project-owned
construction data and is not an admissible final assumption of T1. -/
structure PreE7PrimitiveAffineExceptionalCellConsumerData : Type 1 where
  residualSource : ∀ w (U : PreE7NonPairActionClass w), 5 ≤ w →
    (basePoint : Fin w) →
    (block : OriginalMinimalBlock
      (A := preE7NonPairAction w U) basePoint) →
    (P : PrimitiveAffineProfile block.Component block.Fibre) →
    ImprimitiveAffineResidualCapacityException
      (Nat.card block.Fibre) (Nat.card block.Points)
        (Nat.card block.Component) →
    PreE7RankTailSourceOrYonedaTopData w U

namespace PreE7PrimitiveAffineExceptionalCellConsumerData
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData hiding consume residualSource
/-- Consume a full numerical exception.  The two direct translation cells
are discharged here, before reaching the smaller project-owned residual
menu. -/
noncomputable def consume
    (D : PreE7PrimitiveAffineExceptionalCellConsumerData)
    (hTraceyHalf : TraceyAffineHalfInducedModuleInput)
    (hTraceyLog : TraceyAffineInducedModuleInput)
    (hTraceyRefined : TraceyRefinedInducedModuleInput)
    (hTraceyPerm : TraceyPermutationGeneratorInput)
    {w : ℕ} (U : PreE7NonPairActionClass w) (hw : 5 ≤ w)
    (basePoint : Fin w)
    (block : OriginalMinimalBlock
      (A := preE7NonPairAction w U) basePoint)
    (P : PrimitiveAffineProfile block.Component block.Fibre)
    (h : ImprimitiveAffineCapacityException
      (Nat.card block.Fibre) (Nat.card block.Points)) :
    ComponentSource hTraceyHalf hTraceyLog hTraceyRefined hTraceyPerm block P ⊕
      PreE7RankTailSourceOrYonedaTopData w U := by
  by_cases h38 :
      Nat.card block.Fibre = 3 ∧ Nat.card block.Points = 8
  · letI : Nontrivial block.Fibre :=
      Finite.one_lt_card_iff_nontrivial.mp block.degrees_ge_two.1
    exact .inr (degreeThreeEightTranslationSource block P
      hTraceyHalf hTraceyLog hTraceyRefined hTraceyPerm h38.1 h38.2
    )
  by_cases h54 :
      Nat.card block.Fibre = 5 ∧ Nat.card block.Points = 4
  · letI : Nontrivial block.Fibre :=
      Finite.one_lt_card_iff_nontrivial.mp block.degrees_ge_two.1
    exact .inr (degreeFiveFourTranslationSource block P
      hTraceyHalf hTraceyLog hTraceyRefined hTraceyPerm h54.1 h54.2
    )
  by_cases h3cyclic :
      Nat.card block.Fibre = 3 ∧
        (Nat.card block.Points = 3 ∨ Nat.card block.Points = 4 ∨
          Nat.card block.Points = 12 ∨ Nat.card block.Points = 18) ∧
        Nat.card block.Component ∣ 3
  · rcases h3cyclic with ⟨hr, hs, hcomponent⟩
    by_cases hs3 : Nat.card block.Points = 3
    · exact .inl (ComponentSource.of_degreeThree_threeBlocks_cyclic hTraceyHalf
        hTraceyLog hTraceyRefined hTraceyPerm block P hr hs3 hcomponent)
    by_cases hs4 : Nat.card block.Points = 4
    · exact .inl (ComponentSource.of_degreeThree_fourBlocks_cyclic hTraceyHalf
        hTraceyLog hTraceyRefined hTraceyPerm block P hr hs4 hcomponent)
    by_cases hs12 : Nat.card block.Points = 12
    · exact .inl (ComponentSource.of_degreeThree_twelveBlocks_cyclic hTraceyHalf
        hTraceyLog hTraceyRefined hTraceyPerm block P hr hs12 hcomponent)
    · have hs18 : Nat.card block.Points = 18 :=
        hs.resolve_left hs3 |>.resolve_left hs4 |>.resolve_left hs12
      exact .inl (ComponentSource.of_degreeThree_eighteenBlocks_cyclic hTraceyHalf
        hTraceyLog hTraceyRefined hTraceyPerm block P hr hs18 hcomponent)
  · exact .inr (D.residualSource w U hw basePoint block P
      ⟨h, by simpa only [not_or] using! And.intro h38 h54, h3cyclic⟩)

end PreE7PrimitiveAffineExceptionalCellConsumerData
end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
