
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeFour.PrimitiveAffineDegreeFourResidualAssembly
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeFour.PrimitiveAffineDegreeFourCoarseNonzeroMenu
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.PrimitiveAffineFinalPartialAssembly

/-!
# Weighted sources: `PrimitiveAffineDegreeFourResidualAssembly`

The weighted large residual sector needs the classification sources of `PrimitiveAffineDegreeFourResidualAssembly`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineDegreeFourResidualAssembly`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineDegreeFourResidualAssembly`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteCharacterIntervalNumerics PreE7CompleteCharacterIntervalNumerics.toRankTailSourceOrYonedaTop PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PrimitiveAffineCyclicSource.toRankTailOwnerSource PrimitiveAffineDegreeNineCentralSource.toRankTailOwnerSource PrimitiveAffineDegreeTwentyFiveCentralSource.toRankTailOwnerSource PrimitiveAffineDimensionOrderTailSource.toRankTailOwnerSource PrimitiveAffineImprimitiveBlockTransfer.ComponentSource PrimitiveAffineImprimitiveBlockTransfer.DegreeFourZeroCoreResidualSource PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData.consume PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData.residualSource PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData.source PrimitiveAffineImprimitiveBlockTransfer.boundedCompleteCharacterSource PrimitiveAffineImprimitiveBlockTransfer.degreeFiveCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeFiveFourTranslationSource PrimitiveAffineImprimitiveBlockTransfer.degreeFiveResidualCharacterSource PrimitiveAffineImprimitiveBlockTransfer.degreeFourCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeFourNonzeroCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeFourNonzeroResidualSource PrimitiveAffineImprimitiveBlockTransfer.degreeFourResidualSource_of_zeroCore PrimitiveAffineImprimitiveBlockTransfer.degreeNineResidualCharacterSource PrimitiveAffineImprimitiveBlockTransfer.degreeNineWholeCoreCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeThreeEightTranslationSource PrimitiveAffineImprimitiveBlockTransfer.topTranslationLayerSource PrimitiveAffineImprimitiveBlockTransfer.translationLayerSource PrimitiveAffineMediumOddSource.primitiveAffineMediumOdd_rankTailOwnerSourceData PrimitiveAffineMediumOddSource.source121 PrimitiveAffineMediumOddSource.source125 PrimitiveAffineMediumOddSource.source169 PrimitiveAffineMediumOddSource.source243 PrimitiveAffineMediumOddSource.source289 PrimitiveAffineNonsolubleSource.rankTailOwnerSourceDataOfMargin PrimitiveAffineOrderTailSource.toRankTailOwnerSource PrimitiveAffinePrimeDegreeSource.cyclicOwner PrimitiveAffineResidualDegreeSource PrimitiveAffineSolubleOddOrderSource.toRankTailOwnerSource PrimitiveAffineSolubleSource.toRankTailOwnerSource RelativeCompleteSourceEnvelope.toRankTailSourceOrYonedaTopOfMargin preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop primitiveAffineEvenSoluble_rankTailOwnerSourceData primitiveAffineLarge_rankTailOwnerSourceData primitiveAffinePrimeDegree_rankTailOwnerSourceData primitiveAffineSolubleSmallCentral_rankTailOwnerSourceData
namespace PrimitiveAffineImprimitiveBlockTransfer
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer hiding ComponentSource DegreeFourZeroCoreResidualSource PreE7PrimitiveAffineExceptionalCellConsumerData PreE7PrimitiveAffineExceptionalCellConsumerData.consume PreE7PrimitiveAffineExceptionalCellConsumerData.residualSource PreE7PrimitiveAffineImprimitiveComponentSourceData PreE7PrimitiveAffineImprimitiveComponentSourceData.source boundedCompleteCharacterSource degreeFiveCharacterIntervalSource degreeFiveFourTranslationSource degreeFiveResidualCharacterSource degreeFourCharacterIntervalSource degreeFourNonzeroCharacterIntervalSource degreeFourNonzeroResidualSource degreeFourResidualSource_of_zeroCore degreeNineResidualCharacterSource degreeNineWholeCoreCharacterIntervalSource degreeThreeEightTranslationSource topTranslationLayerSource translationLayerSource
/-- The zero-core construction boundary left after the nonzero Tracey menu.
It receives the literal degree-four exception witness, so its implementation
can invoke the proved zero-core exceptional exhaustion without reconstructing
or widening the finite menu. -/
abbrev DegreeFourZeroCoreResidualSource :=
  ∀ {w : ℕ} (U : PreE7NonPairActionClass w) (_hw : 5 ≤ w)
    (basePoint : Fin w)
    (block : OriginalMinimalBlock
      (A := preE7NonPairAction w U) basePoint)
    (P : PrimitiveAffineProfile block.Component block.Fibre)
    [Nontrivial block.Fibre],
    ImprimitiveAffineResidualCapacityException
        (Nat.card block.Fibre) (Nat.card block.Points)
        (Nat.card block.Component) →
    Nat.card block.Fibre = 4 →
    ComponentSource.IsDegreeFourTwentyFourExceptionalBlockCount
        (Nat.card block.Points) →
    degreeFourTernaryCore block P = ⊥ →
    PreE7RankTailSourceOrYonedaTopData w U

/-- The nonzero-core half of the final degree-four residual source.  It uses
the exact `ACOMP` character owner already assigned to affine component
intervals and derives the finite width bound from the retained numerical
exception witness. -/
noncomputable def degreeFourNonzeroResidualSource
    (hZmud : ZmudFaithfulCharacterTupleInput)
    (lit : PreE7CharacterLiterature)
    (hMN : McIverNeumannPermutationGeneratorBound)
    (hClifford : CliffordHomogeneousRestriction.Input)
    (hTraceyPerm : TraceyPermutationGeneratorInput)
    {w : ℕ} (U : PreE7NonPairActionClass w) (_hw : 5 ≤ w)
    (basePoint : Fin w)
    (block : OriginalMinimalBlock
      (A := preE7NonPairAction w U) basePoint)
    (P : PrimitiveAffineProfile block.Component block.Fibre)
    [Nontrivial block.Fibre]
    (_hres : ImprimitiveAffineResidualCapacityException
      (Nat.card block.Fibre) (Nat.card block.Points)
      (Nat.card block.Component))
    (hr : Nat.card block.Fibre = 4)
    (hs : ComponentSource.IsDegreeFourTwentyFourExceptionalBlockCount
      (Nat.card block.Points))
    (hD : degreeFourTernaryCore block P ≠ ⊥) :
    PreE7RankTailSourceOrYonedaTopData w U := by
  exact degreeFourNonzeroCharacterIntervalSource block P hZmud lit .acomp
    hMN hClifford hTraceyPerm hr block.degrees_ge_two.2
    (degreeFourTwentyFourExceptionalBlockCount_le_3072 hs) hD

/-- Exhaust the complete degree-four residual lane once the adjacent
zero-core endpoint has been supplied.  The case split is on the literal
capacity-exception constructor and on the literal ternary core; no new
classification or counting premise is introduced here. -/
noncomputable def degreeFourResidualSource_of_zeroCore
    (hZmud : ZmudFaithfulCharacterTupleInput)
    (lit : PreE7CharacterLiterature)
    (hMN : McIverNeumannPermutationGeneratorBound)
    (hClifford : CliffordHomogeneousRestriction.Input)
    (hTraceyPerm : TraceyPermutationGeneratorInput)
    (zeroCore : DegreeFourZeroCoreResidualSource) :
    PrimitiveAffineResidualDegreeSource 4 := by
  intro w U hw basePoint block P hres hr
  letI : Nontrivial block.Fibre :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hr]; norm_num)
  refine Classical.choice ?_
  cases hcap : hres.toCapacityException with
  | degreeTwo hr' hs => omega
  | degreeThree hr' hs => omega
  | degreeFive hr' hs => omega
  | degreeEight hr' hs => omega
  | degreeNine hr' hs => omega
  | degreeSixteen hr' hs => omega
  | degreeFour hr' hs =>
      by_cases hD : degreeFourTernaryCore block P = ⊥
      · exact ⟨zeroCore U hw basePoint block P hres hr hs hD⟩
      · exact ⟨degreeFourNonzeroResidualSource hZmud lit hMN
          hClifford hTraceyPerm U hw basePoint block P hres hr hs hD⟩

end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
