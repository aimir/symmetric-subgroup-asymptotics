module

public import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineProfileParity
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.PrimitiveAffineSolubleSource

@[expose] public section

/-!
# Weighted sources: `PrimitiveAffineProfileParity`

The weighted large residual sector needs the classification sources of `PrimitiveAffineProfileParity`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineProfileParity`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineProfileParity`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace PrimitiveAffineProfile
open _root_.SymmetricSubgroupAsymptotics.PrimitiveAffineProfile
variable {L : Type} [Group L] {w : ℕ} [MulAction L (Fin w)]
  (P : PrimitiveAffineProfile L (Fin w))
end PrimitiveAffineProfile
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PrimitiveAffineSolubleSource.toRankTailOwnerSource preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop primitiveAffineEvenSoluble_rankTailOwnerSourceData
variable {w : ℕ}
/-- Every even-degree, sub-`1024`, soluble primitive affine profile supplies
the concrete SAPRIM source.  All side conditions are derived from the literal
profile and the retained non-2 action. -/
noncomputable def primitiveAffineEvenSoluble_rankTailOwnerSourceData
    {w : ℕ} (U : PreE7NonPairActionClass w)
    (hw6 : 6 ≤ w) (hw1024 : w < 1024) (hweven : Even w)
    (hprimitive : MulAction.IsPreprimitive
      (preE7NonPairAction w U) (Fin w))
    (P : PrimitiveAffineProfile (preE7NonPairAction w U) (Fin w))
    (hsolvable : Group.IsSolvable (P.complement ⟨0, by omega⟩)) :
    PreE7RankTailOwnerSourceData w U := by
  let x : Fin w := ⟨0, by omega⟩
  letI : Nontrivial (P.complement x) :=
    complement_nontrivial_of_even_nonTwo P x hweven
  letI : Group.IsSolvable (P.complement x) := hsolvable
  let D : SolubleDerivedLength (P.complement x) :=
    Classical.choice (SolubleDerivedLength.nonempty _ inferInstance)
  exact PrimitiveAffineSolubleSource.toRankTailOwnerSource
    P x hw6 hw1024 hweven hprimitive D

end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
