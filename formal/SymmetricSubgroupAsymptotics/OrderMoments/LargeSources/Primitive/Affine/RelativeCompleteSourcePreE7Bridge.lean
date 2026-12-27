
import SymmetricSubgroupAsymptotics.Primitive.Affine.RelativeCompleteSourcePreE7Bridge
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7OrdinaryNumericalInstances
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.RelativeCompleteSourceEnvelope

/-!
# Weighted sources: `RelativeCompleteSourcePreE7Bridge`

The weighted large residual sector needs the classification sources of `RelativeCompleteSourcePreE7Bridge`
with their per-source envelopes. This file repeats the declarations of `RelativeCompleteSourcePreE7Bridge`
that build those sources, over the weighted source types. Every other declaration is
used from `RelativeCompleteSourcePreE7Bridge`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData RelativeCompleteSourceEnvelope.toRankTailSourceOrYonedaTopOfMargin preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop
variable {w : ℕ} {U : PreE7NonPairActionClass w}
namespace RelativeCompleteSourceEnvelope
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.RelativeCompleteSourceEnvelope hiding toRankTailSourceOrYonedaTopOfMargin
namespace PreE7Margin
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.RelativeCompleteSourceEnvelope.PreE7Margin
variable (E : RelativeCompleteSourceEnvelope (preE7NonPairAction w U))
  (M : PreE7Margin E)
include M
end PreE7Margin
/-- Direct source construction from the two genuine component estimates.
The comparator is padded only after the exact complete-source transfer has
been proved. -/
noncomputable def toRankTailSourceOrYonedaTopOfMargin
    (family : PreE7NoPairNoC3EarlierOwnerFamily)
    (E : RelativeCompleteSourceEnvelope (preE7NonPairAction w U))
    (M : PreE7Margin E) :
    PreE7RankTailSourceOrYonedaTopData w U := by
  let E' := preE7Pad E
  let delta := paddedComparatorDelta preE7CharacterRho E.eta E.v w
  let cutoff := (paddedComparatorDegree preE7CharacterRho E.v w : ℝ) / 8 +
    delta / 2
  let alpha := E.eta + cutoff
  let C : PreE7CompleteSourceComparatorCertificate family w U :=
    { R := E'.R
      groupR := E'.groupR
      finiteR := E'.finiteR
      v := E'.v
      action := E'.action
      action_injective := E'.action_injective
      D := E'.coefficient
      T := fun _ ↦ 0
      eta := E'.eta
      delta := delta
      cutoff := cutoff
      alpha := alpha
      theta := 0
      alpha_eq := rfl
      D_nonneg := E'.coefficient_nonneg
      T_nonneg := fun _ ↦ le_rfl
      broad_source_envelope := by
        intro b J
        calc
          fusionCompleteSourceSum (preE7NonPairAction w U)
              (preE7NoPairNoC3BroadActionPredicate w U b) J ≤
              completeQuotientWeight (R := preE7NonPairAction w U) J :=
            broad_source_le_completeQuotientWeight E' b J
          _ ≤ E'.coefficient b * (2 : ℝ) ^ (E'.eta * b) *
              completeQuotientWeight (R := E'.R) J := E'.bound b J
          _ = (E'.coefficient b * (2 : ℝ) ^ (E'.eta * b)) *
                completeQuotientWeight (R := E'.R) J +
              0 * (2 : ℝ) ^ ((0 : ℝ) * b) := by simp }
  let package : PreE7EarlierNumericalPackage family w U :=
    .ofAffinePackage C.localPackage (by
      simpa only [E', delta, cutoff, alpha] using! M.parameters E) (by
      intro b
      simpa only [E', preE7Pad, pad] using! M.coefficient_bound b) (by
      intro b
      change (0 : ℝ) ≤ _
      positivity)
  exact .inl (.ordinary family (.package
    (_root_.SymmetricSubgroupAsymptotics.OrderMoments.PreE7EarlierOrderPackage.ofCompleteSourceBase
      C package rfl)))

end RelativeCompleteSourceEnvelope
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
