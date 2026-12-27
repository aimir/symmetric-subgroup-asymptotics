module

public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7CompleteCharacterIntervalSource
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7CompleteSourceRankTailBridge
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure

@[expose] public section

/-!
# Weighted sources: `Non2PreE7CompleteCharacterIntervalSource`

The weighted large residual sector needs the classification sources of `Non2PreE7CompleteCharacterIntervalSource`
with their per-source envelopes. This file repeats the declarations of `Non2PreE7CompleteCharacterIntervalSource`
that build those sources, over the weighted source types. Every other declaration is
used from `Non2PreE7CompleteCharacterIntervalSource`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
/-- The old type `CompleteCharacterIntervalData`. Its weighted methods live in this namespace. -/
abbrev CompleteCharacterIntervalData := @_root_.SymmetricSubgroupAsymptotics.CompleteCharacterIntervalData

namespace CompleteCharacterIntervalData
open _root_.SymmetricSubgroupAsymptotics.CompleteCharacterIntervalData
variable {w : ℕ} {U : Subgroup (Equiv.Perm (Fin w))}
  (D : CompleteCharacterIntervalData U)
end CompleteCharacterIntervalData
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteCharacterIntervalNumerics PreE7CompleteCharacterIntervalNumerics.toRankTailSourceOrYonedaTop PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData
/-- The old type `PreE7CompleteCharacterIntervalNumerics`. Its weighted methods live in this namespace. -/
abbrev PreE7CompleteCharacterIntervalNumerics := @_root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7CompleteCharacterIntervalNumerics

namespace PreE7CompleteCharacterIntervalNumerics
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7CompleteCharacterIntervalNumerics hiding toRankTailSourceOrYonedaTop
variable {w : ℕ} {i : PreE7NonPairActionClass w}
  {D : CompleteCharacterIntervalData (preE7NonPairAction w i)}
  (N : PreE7CompleteCharacterIntervalNumerics D)
/-- Final source exported to the primitive-affine exceptional-cell
consumer. -/
noncomputable def toRankTailSourceOrYonedaTop
    (lit : PreE7CharacterLiterature)
    (family : PreE7NoPairNoC3EarlierOwnerFamily) :
    PreE7RankTailSourceOrYonedaTopData w i :=
  .inl (_root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7CompleteSourceNumericalData.toRankTailOwnerSource (D := (N.numericalData lit family)))

end PreE7CompleteCharacterIntervalNumerics
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
