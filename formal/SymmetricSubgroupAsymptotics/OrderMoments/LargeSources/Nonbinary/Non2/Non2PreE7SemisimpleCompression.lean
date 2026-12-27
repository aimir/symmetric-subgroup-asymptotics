module

public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7SemisimpleCompression
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7CompleteSourceRankTailBridge
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure

@[expose] public section

/-!
# Weighted sources: `Non2PreE7SemisimpleCompression`

The weighted large residual sector needs the classification sources of `Non2PreE7SemisimpleCompression`
with their per-source envelopes. This file repeats the declarations of `Non2PreE7SemisimpleCompression`
that build those sources, over the weighted source types. Every other declaration is
used from `Non2PreE7SemisimpleCompression`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData
/-- The old type `PreE7SemisimpleCompressionData`. Its weighted methods live in this namespace. -/
abbrev PreE7SemisimpleCompressionData := @_root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7SemisimpleCompressionData

namespace PreE7SemisimpleCompressionData
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7SemisimpleCompressionData hiding toRankTailOwnerSource
variable {w : ℕ} {i : PreE7NonPairActionClass w}
  (D : PreE7SemisimpleCompressionData w i)
/-- Complete semisimple compression is a concrete `.comp` owner at the
source-level T1 exhaustion boundary. -/
noncomputable def toRankTailOwnerSource
    (hOuter : SemisimpleOuterFactorPermutationBound) :
    PreE7RankTailOwnerSourceData w i :=
  (_root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource (D := (D.completeSourceData hOuter)))

end PreE7SemisimpleCompressionData
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
