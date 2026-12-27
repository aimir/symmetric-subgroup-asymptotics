module

public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7SemisimpleCompressionClosure
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7SemisimpleCompression

@[expose] public section

/-!
# Weighted sources: `Non2PreE7SemisimpleCompressionClosure`

The weighted large residual sector needs the classification sources of `Non2PreE7SemisimpleCompressionClosure`
with their per-source envelopes. This file repeats the declarations of `Non2PreE7SemisimpleCompressionClosure`
that build those sources, over the weighted source types. Every other declaration is
used from `Non2PreE7SemisimpleCompressionClosure`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData
/-- Exact post-compression structural obligation on one retained action. -/
abbrev PreE7CompressionOrSourceOrYonedaTopData
    (w : ℕ) (U : PreE7NonPairActionClass w) :=
  PreE7SemisimpleCompressionData w U ⊕
    PreE7RankTailSourceOrYonedaTopData w U

/-- A compression witness becomes the concrete `.comp` source; every other
source is retained literally. -/
noncomputable def
    PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData
    (hOuter : SemisimpleOuterFactorPermutationBound)
    {w : ℕ} {U : PreE7NonPairActionClass w}
    (D : PreE7CompressionOrSourceOrYonedaTopData w U) :
    PreE7RankTailSourceOrYonedaTopData w U :=
  match D with
  | .inl compression => .inl ((_root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7SemisimpleCompressionData.toRankTailOwnerSource (D := compression)) hOuter)
  | .inr source => source

end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
