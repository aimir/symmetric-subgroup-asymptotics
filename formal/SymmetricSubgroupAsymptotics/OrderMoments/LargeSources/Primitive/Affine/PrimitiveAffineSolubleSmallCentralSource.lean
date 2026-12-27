
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineSolubleSmallCentralSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7OrdinaryNumericalInstances
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure

/-!
# Weighted sources: `PrimitiveAffineSolubleSmallCentralSource`

The weighted large residual sector needs the classification sources of `PrimitiveAffineSolubleSmallCentralSource`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineSolubleSmallCentralSource`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineSolubleSmallCentralSource`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PrimitiveAffineCyclicSource.toRankTailOwnerSource PrimitiveAffineDegreeNineCentralSource.toRankTailOwnerSource PrimitiveAffineDegreeTwentyFiveCentralSource.toRankTailOwnerSource PrimitiveAffineDimensionOrderTailSource.toRankTailOwnerSource PrimitiveAffineMediumOddSource.primitiveAffineMediumOdd_rankTailOwnerSourceData PrimitiveAffineMediumOddSource.source121 PrimitiveAffineMediumOddSource.source125 PrimitiveAffineMediumOddSource.source169 PrimitiveAffineMediumOddSource.source243 PrimitiveAffineMediumOddSource.source289 PrimitiveAffineOrderTailSource.toRankTailOwnerSource PrimitiveAffineSolubleSource.toRankTailOwnerSource preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop primitiveAffineEvenSoluble_rankTailOwnerSourceData primitiveAffineSolubleSmallCentral_rankTailOwnerSourceData
namespace PrimitiveAffineDegreeNineCentralSource
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineDegreeNineCentralSource hiding toRankTailOwnerSource
variable (U : PreE7NonPairActionClass 9)
  (P : PrimitiveAffineProfile (preE7NonPairAction 9 U) (Fin 9))
  (hprimitive : MulAction.IsPreprimitive
    (preE7NonPairAction 9 U) (Fin 9))
  (x : Fin 9) (D : SolubleDerivedLength (P.complement x))
  (hcomp : Nat.card (P.complement x) ≤ 48)
  (M : DegreeNineCentralProductModel (P.complement x))
include P hprimitive x D hcomp M in
noncomputable def toRankTailOwnerSource :
    PreE7RankTailOwnerSourceData 9 U :=
  .ordinary .saprim (.small
    (numericalData U P hprimitive x D hcomp M))

end PrimitiveAffineDegreeNineCentralSource
namespace PrimitiveAffineDegreeTwentyFiveCentralSource
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineDegreeTwentyFiveCentralSource hiding toRankTailOwnerSource
variable (U : PreE7NonPairActionClass 25)
  (P : PrimitiveAffineProfile (preE7NonPairAction 25 U) (Fin 25))
  (hprimitive : MulAction.IsPreprimitive
    (preE7NonPairAction 25 U) (Fin 25))
  (x : Fin 25) (D : SolubleDerivedLength (P.complement x))
  (hcomp : Nat.card (P.complement x) ≤ 96)
  (M : DegreeTwentyFiveCentralFourModel (P.complement x))
  (hgen : PermutationSubgroupGeneratorBound)
  (hKP : KovacsPraegerAbelianizationBound)
include P hprimitive x D hcomp M hgen hKP in
noncomputable def toRankTailOwnerSource :
    PreE7RankTailOwnerSourceData 25 U :=
  .ordinary .saprim (.small
    (numericalData U P hprimitive x D hcomp M hgen hKP))

end PrimitiveAffineDegreeTwentyFiveCentralSource
noncomputable def primitiveAffineSolubleSmallCentral_rankTailOwnerSourceData
    {w : ℕ}
    (published : PublishedSolublePrimitiveAffineSmallCentralInput)
    (hgen : PermutationSubgroupGeneratorBound)
    (hKP : KovacsPraegerAbelianizationBound)
    (U : PreE7NonPairActionClass w)
    (hprimitive : MulAction.IsPreprimitive
      (preE7NonPairAction w U) (Fin w))
    (P : PrimitiveAffineProfile (preE7NonPairAction w U) (Fin w))
    (hdegree : w = 9 ∨ w = 25)
    (hsolvable : Group.IsSolvable (P.complement ⟨0, by omega⟩)) :
    PreE7RankTailOwnerSourceData w U := by
  by_cases h9 : w = 9
  · subst w
    let x : Fin 9 := ⟨0, by norm_num⟩
    letI : Nontrivial (P.complement x) :=
      complement_nontrivial_of_proper_prime_divisor P hprimitive x
        (q := 3) (by norm_num) (by norm_num) (by norm_num)
    letI : Group.IsSolvable (P.complement x) := hsolvable
    let D : SolubleDerivedLength (P.complement x) :=
      Classical.choice (SolubleDerivedLength.nonempty _ inferInstance)
    exact PrimitiveAffineDegreeNineCentralSource.toRankTailOwnerSource
      U P hprimitive x D (P.complement_card_le_48_degreeNine hprimitive x)
      (P.degreeNineCentralProductModel hprimitive x)
  · have h25 : w = 25 := hdegree.resolve_left h9
    subst w
    let x : Fin 25 := ⟨0, by norm_num⟩
    letI : Nontrivial (P.complement x) :=
      complement_nontrivial_of_proper_prime_divisor P hprimitive x
        (q := 5) (by norm_num) (by norm_num) (by norm_num)
    letI : Group.IsSolvable (P.complement x) := hsolvable
    let D : SolubleDerivedLength (P.complement x) :=
      Classical.choice (SolubleDerivedLength.nonempty _ inferInstance)
    let M := DegreeTwentyFiveCentralFourModel.ofTopDatum
      (published.degreeTwentyFiveProjectiveDatum U P hprimitive x hsolvable)
    exact PrimitiveAffineDegreeTwentyFiveCentralSource.toRankTailOwnerSource
      U P hprimitive x D M.source_card_le_96 M hgen hKP

end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
