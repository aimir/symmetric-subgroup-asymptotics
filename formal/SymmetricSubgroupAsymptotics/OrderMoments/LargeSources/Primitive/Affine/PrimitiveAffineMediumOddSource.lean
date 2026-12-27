module

public import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineMediumOddSource
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.PrimitiveAffineDimensionOrderTailSource

@[expose] public section

/-!
# Weighted sources: `PrimitiveAffineMediumOddSource`

The weighted large residual sector needs the classification sources of `PrimitiveAffineMediumOddSource`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineMediumOddSource`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineMediumOddSource`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace PrimitiveAffineProfile
open _root_.SymmetricSubgroupAsymptotics.PrimitiveAffineProfile
variable {L : Type} [Group L] {w : ℕ} [MulAction L (Fin w)] [Finite L]
  (P : PrimitiveAffineProfile L (Fin w))
end PrimitiveAffineProfile
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PrimitiveAffineCyclicSource.toRankTailOwnerSource PrimitiveAffineDimensionOrderTailSource.toRankTailOwnerSource PrimitiveAffineMediumOddSource.primitiveAffineMediumOdd_rankTailOwnerSourceData PrimitiveAffineMediumOddSource.source121 PrimitiveAffineMediumOddSource.source125 PrimitiveAffineMediumOddSource.source169 PrimitiveAffineMediumOddSource.source243 PrimitiveAffineMediumOddSource.source289 PrimitiveAffineOrderTailSource.toRankTailOwnerSource PrimitiveAffineSolubleSource.toRankTailOwnerSource preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop primitiveAffineEvenSoluble_rankTailOwnerSourceData
namespace PrimitiveAffineMediumOddSource
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineMediumOddSource hiding primitiveAffineMediumOdd_rankTailOwnerSourceData source121 source125 source169 source243 source289
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineDimensionOrderTailSource hiding toRankTailOwnerSource
open _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineDimensionOrderTailSource
variable {w : ℕ} {U : PreE7NonPairActionClass w}
noncomputable def source121 {U : PreE7NonPairActionClass 121}
    (P : PrimitiveAffineProfile (preE7NonPairAction 121 U) (Fin 121))
    (hprimitive : MulAction.IsPreprimitive
      (preE7NonPairAction 121 U) (Fin 121))
    (hgen : PermutationSubgroupGeneratorBound) :
    PreE7RankTailOwnerSourceData 121 U := by
  let x : Fin 121 := ⟨0, by norm_num⟩
  let C := P.elementaryChart hprimitive
  have hd : C.d = 2 := C.dimension_eq_of_degree_eq_prime_pow P x
    (by norm_num : Nat.Prime 11) (by norm_num) (by norm_num)
  let D : CeilingData P := ceilingDataOfDimension P hprimitive x 21
    (by norm_num) (by
      change 121 ^ (C.d + 1) ≤ 2 ^ 21
      norm_num [hd])
    (by norm_num [preE7CharacterWindow, preE7CharacterRho, halfDegree])
    (by norm_num)
  exact toRankTailOwnerSource P D hprimitive x hgen

noncomputable def source125 {U : PreE7NonPairActionClass 125}
    (P : PrimitiveAffineProfile (preE7NonPairAction 125 U) (Fin 125))
    (hprimitive : MulAction.IsPreprimitive
      (preE7NonPairAction 125 U) (Fin 125))
    (hgen : PermutationSubgroupGeneratorBound) :
    PreE7RankTailOwnerSourceData 125 U := by
  let x : Fin 125 := ⟨0, by norm_num⟩
  let C := P.elementaryChart hprimitive
  have hd : C.d = 3 := C.dimension_eq_of_degree_eq_prime_pow P x
    (by norm_num : Nat.Prime 5) (by norm_num) (by norm_num)
  let D : CeilingData P := ceilingDataOfDimension P hprimitive x 28
    (by norm_num) (by
      change 125 ^ (C.d + 1) ≤ 2 ^ 28
      norm_num [hd])
    (by norm_num [preE7CharacterWindow, preE7CharacterRho, halfDegree])
    (by norm_num)
  exact toRankTailOwnerSource P D hprimitive x hgen

noncomputable def source169 {U : PreE7NonPairActionClass 169}
    (P : PrimitiveAffineProfile (preE7NonPairAction 169 U) (Fin 169))
    (hprimitive : MulAction.IsPreprimitive
      (preE7NonPairAction 169 U) (Fin 169))
    (hgen : PermutationSubgroupGeneratorBound) :
    PreE7RankTailOwnerSourceData 169 U := by
  let x : Fin 169 := ⟨0, by norm_num⟩
  let C := P.elementaryChart hprimitive
  have hd : C.d = 2 := C.dimension_eq_of_degree_eq_prime_pow P x
    (by norm_num : Nat.Prime 13) (by norm_num) (by norm_num)
  let D : CeilingData P := ceilingDataOfDimension P hprimitive x 23
    (by norm_num) (by
      change 169 ^ (C.d + 1) ≤ 2 ^ 23
      norm_num [hd])
    (by norm_num [preE7CharacterWindow, preE7CharacterRho, halfDegree])
    (by norm_num)
  exact toRankTailOwnerSource P D hprimitive x hgen

noncomputable def source243 {U : PreE7NonPairActionClass 243}
    (P : PrimitiveAffineProfile (preE7NonPairAction 243 U) (Fin 243))
    (hprimitive : MulAction.IsPreprimitive
      (preE7NonPairAction 243 U) (Fin 243))
    (hgen : PermutationSubgroupGeneratorBound) :
    PreE7RankTailOwnerSourceData 243 U := by
  let x : Fin 243 := ⟨0, by norm_num⟩
  let C := P.elementaryChart hprimitive
  have hd : C.d = 5 := C.dimension_eq_of_degree_eq_prime_pow P x
    (by norm_num : Nat.Prime 3) (by norm_num) (by norm_num)
  let D : CeilingData P := ceilingDataOfDimension P hprimitive x 48
    (by norm_num) (by
      change 243 ^ (C.d + 1) ≤ 2 ^ 48
      norm_num [hd])
    (by norm_num [preE7CharacterWindow, preE7CharacterRho, halfDegree])
    (by norm_num)
  exact toRankTailOwnerSource P D hprimitive x hgen

noncomputable def source289 {U : PreE7NonPairActionClass 289}
    (P : PrimitiveAffineProfile (preE7NonPairAction 289 U) (Fin 289))
    (hprimitive : MulAction.IsPreprimitive
      (preE7NonPairAction 289 U) (Fin 289))
    (hgen : PermutationSubgroupGeneratorBound) :
    PreE7RankTailOwnerSourceData 289 U := by
  let x : Fin 289 := ⟨0, by norm_num⟩
  let C := P.elementaryChart hprimitive
  have hd : C.d = 2 := C.dimension_eq_of_degree_eq_prime_pow P x
    (by norm_num : Nat.Prime 17) (by norm_num) (by norm_num)
  let D : CeilingData P := ceilingDataOfDimension P hprimitive x 25
    (by norm_num) (by
      change 289 ^ (C.d + 1) ≤ 2 ^ 25
      norm_num [hd])
    (by norm_num [preE7CharacterWindow, preE7CharacterRho, halfDegree])
    (by norm_num)
  exact toRankTailOwnerSource P D hprimitive x hgen

/-- Every primitive affine profile in one of the five medium composite odd
degrees supplies a concrete SAPRIM owner, without a finite catalogue. -/
noncomputable def primitiveAffineMediumOdd_rankTailOwnerSourceData
    (P : PrimitiveAffineProfile (preE7NonPairAction w U) (Fin w))
    (hprimitive : MulAction.IsPreprimitive
      (preE7NonPairAction w U) (Fin w))
    (hdegree : w = 121 ∨ w = 125 ∨ w = 169 ∨ w = 243 ∨ w = 289)
    (hgen : PermutationSubgroupGeneratorBound) :
    PreE7RankTailOwnerSourceData w U := by
  by_cases h : w = 121
  · subst w
    exact source121 P hprimitive hgen
  by_cases h' : w = 125
  · subst w
    exact source125 P hprimitive hgen
  by_cases h'' : w = 169
  · subst w
    exact source169 P hprimitive hgen
  by_cases h''' : w = 243
  · subst w
    exact source243 P hprimitive hgen
  · have h289 : w = 289 := by
      rcases hdegree with h121 | h125 | h169 | h243 | h289
      · exact False.elim (h h121)
      · exact False.elim (h' h125)
      · exact False.elim (h'' h169)
      · exact False.elim (h''' h243)
      · exact h289
    subst w
    exact source289 P hprimitive hgen

end PrimitiveAffineMediumOddSource
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
