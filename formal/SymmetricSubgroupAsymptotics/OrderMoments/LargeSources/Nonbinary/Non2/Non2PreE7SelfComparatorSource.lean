module

public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7SelfComparatorSource
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7OrdinaryNumericalInstances
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure

@[expose] public section

/-!
# Weighted sources: `Non2PreE7SelfComparatorSource`

The weighted large residual sector needs the classification sources of `Non2PreE7SelfComparatorSource`
with their per-source envelopes. This file repeats the declarations of `Non2PreE7SelfComparatorSource`
that build those sources, over the weighted source types. Every other declaration is
used from `Non2PreE7SelfComparatorSource`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding DegreeSixSelfComparatorSource.source PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SelfComparatorSource PreE7SelfComparatorSource.toRankTailSourceOrYonedaTop PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PreE7UniformQuotientTailSourceData PreE7UniformQuotientTailSourceData.toRankTailSourceOrYonedaTop PrimitiveAffineDegreeSixOddIndexTailSource.source
/-- The old type `PreE7SelfComparatorSource`. Its weighted methods live in this namespace. -/
abbrev PreE7SelfComparatorSource := @_root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7SelfComparatorSource

namespace PreE7SelfComparatorSource
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7SelfComparatorSource hiding toRankTailSourceOrYonedaTop
variable {w : ℕ} {U : PreE7NonPairActionClass w}
  (S : PreE7SelfComparatorSource w U)
/-- Final source used by the affine exceptional-cell dispatcher. -/
noncomputable def toRankTailSourceOrYonedaTop :
    PreE7RankTailSourceOrYonedaTopData w U :=
  .inl (.ordinary .acert (.small S.numericalData))

end PreE7SelfComparatorSource
namespace DegreeSixSelfComparatorSource
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.DegreeSixSelfComparatorSource hiding source
variable (U : PreE7NonPairActionClass 6)
/-- At physical width six, every faithful representation of the same group
on two, three, four, or five points is an admissible self-comparator. -/
noncomputable def source
    (degree : ℕ) (hdegree_two : 2 ≤ degree) (hdegree_five : degree ≤ 5)
    (action : preE7NonPairAction 6 U →* Equiv.Perm (Fin degree))
    (haction : Function.Injective action) :
    PreE7RankTailSourceOrYonedaTopData 6 U :=
  (_root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7SelfComparatorSource.toRankTailSourceOrYonedaTop (S := (PreE7SelfComparatorSource.mk degree hdegree_two action haction (by
      have hd : (degree : ℝ) ≤ 5 := by exact_mod_cast hdegree_five
      norm_num [preE7CharacterRho, evenWidth, halfDegree]
      linarith) (by
        norm_num [preE7CharacterWindow, preE7CharacterRho, halfDegree])
      (normal_menu U))))

end DegreeSixSelfComparatorSource
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
