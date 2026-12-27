module

public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7AbstractS4Source
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7OrdinaryNumericalInstances
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure

@[expose] public section

/-!
# Weighted sources: `Non2PreE7AbstractS4Source`

The weighted large residual sector needs the classification sources of `Non2PreE7AbstractS4Source`
with their per-source envelopes. This file repeats the declarations of `Non2PreE7AbstractS4Source`
that build those sources, over the weighted source types. Every other declaration is
used from `Non2PreE7AbstractS4Source`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7AbstractS4Source PreE7AbstractS4Source.toRankTailOwnerSource PreE7CompleteSourceNumericalData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleDirectCompleteSourceData PreE7SmallAdditiveData
open Equiv
/-- The old type `PreE7AbstractS4Source`. Its weighted methods live in this namespace. -/
abbrev PreE7AbstractS4Source := @_root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7AbstractS4Source

namespace PreE7AbstractS4Source
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7AbstractS4Source hiding toRankTailOwnerSource
variable {i : PreE7NonPairActionClass 6} (S : PreE7AbstractS4Source i)
/-- An abstract width-six `S4` action enters the concrete owner sum used by
the final T1 exhaustion. -/
noncomputable def toRankTailOwnerSource :
    PreE7RankTailOwnerSourceData 6 i :=
  .ordinary .s4 (.small S.numericalData)

end PreE7AbstractS4Source
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
