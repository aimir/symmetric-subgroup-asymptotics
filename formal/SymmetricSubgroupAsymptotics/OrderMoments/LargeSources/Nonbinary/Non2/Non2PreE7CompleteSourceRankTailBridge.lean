module

public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7CompleteSourceRankTailBridge
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7CompleteSourceComparator
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7OrdinaryNumericalInstances
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure

@[expose] public section

/-!
# Weighted sources: `Non2PreE7CompleteSourceRankTailBridge`

The weighted large residual sector needs the classification sources of `Non2PreE7CompleteSourceRankTailBridge`
with their per-source envelopes. This file repeats the declarations of `Non2PreE7CompleteSourceRankTailBridge`
that build those sources, over the weighted source types. Every other declaration is
used from `Non2PreE7CompleteSourceRankTailBridge`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData
/-- A semisimple quotient comparator is already a concrete owner source at
the final T1 exhaustion boundary. -/
noncomputable def PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource
    {family : PreE7NoPairNoC3EarlierOwnerFamily}
    {w : ℕ} {i : PreE7NonPairActionClass w}
    (D : PreE7SemisimpleCompleteSourceData family w i) :
    PreE7RankTailOwnerSourceData w i :=
  .ordinary family (.completeSource D.numericalData)

/-- The variant whose quotient moment and outer factor were bounded together
also enters the final catalogue without weakening its complete-source bound. -/
noncomputable def
    PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource
    {family : PreE7NoPairNoC3EarlierOwnerFamily}
    {w : ℕ} {i : PreE7NonPairActionClass w}
    (D : PreE7SemisimpleDirectCompleteSourceData family w i) :
    PreE7RankTailOwnerSourceData w i :=
  .ordinary family (.completeSource D.numericalData)

/-- Any already assembled direct complete-source numerical certificate is a
literal ordinary owner source for the final rank-tail catalogue. -/
noncomputable def PreE7CompleteSourceNumericalData.toRankTailOwnerSource
    {family : PreE7NoPairNoC3EarlierOwnerFamily}
    {w : ℕ} {i : PreE7NonPairActionClass w}
    (D : PreE7CompleteSourceNumericalData family w i) :
    PreE7RankTailOwnerSourceData w i :=
  .ordinary family (.completeSource D)

end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
