import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7SmallWidthMenu
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7OrdinaryNumericalInstances
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.NaturalA4OrderPackage

/-!
# Weighted sources: `Non2PreE7SmallWidthMenu`

The weighted large residual sector needs the classification sources of `Non2PreE7SmallWidthMenu`
with their per-source envelopes. This file repeats the declarations of `Non2PreE7SmallWidthMenu`
that build those sources, over the weighted source types. Every other declaration is
used from `Non2PreE7SmallWidthMenu`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteSourceNumericalData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleDirectCompleteSourceData PreE7SmallAdditiveData preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop
/-- The exact numerical source attached to a retained width-four action. -/
noncomputable def preE7WidthFourRankTailOwnerSource
    (U : PreE7NonPairActionClass 4) :
    PreE7RankTailOwnerSourceData 4 U := by
  by_cases hA4 : preE7NonPairAction 4 U = alternatingGroup (Fin 4)
  · exact .ordinary .saprim (.package
      (_root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7NaturalA4Source.orderPackage
        ({ degree := rfl, alternating := hA4 } :
          PreE7NaturalA4Source 4 U)))
  · have hS4 :=
      (preE7NonPairAction_degreeFour_eq_alternating_or_top U).resolve_left hA4
    exact .ordinary .s4 (.small
      (preE7_s4_numericalData 4 U
        ({ degree := rfl, full := hS4 } : PreE7S4Source 4 U)))

/-- Width four is completely discharged in the source-or-Yoneda-top
interface used by the primitive catalogue assembly. -/
noncomputable def preE7WidthFourSourceOrYonedaTop
    (U : PreE7NonPairActionClass 4) :
    PreE7RankTailSourceOrYonedaTopData 4 U :=
  .inl (preE7WidthFourRankTailOwnerSource U)

end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
