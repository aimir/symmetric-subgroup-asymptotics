
import SymmetricSubgroupAsymptotics.Assembly.CFSGPrimitiveAffineFullTraceSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7OrdinaryNumericalInstances
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure

/-!
# Weighted sources: `CFSGPrimitiveAffineFullTraceSource`

The weighted large residual sector needs the classification sources of `CFSGPrimitiveAffineFullTraceSource`
with their per-source envelopes. This file repeats the declarations of `CFSGPrimitiveAffineFullTraceSource`
that build those sources, over the weighted source types. Every other declaration is
used from `CFSGPrimitiveAffineFullTraceSource`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
open scoped BigOperators
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding CFSGPrimitiveAffineFullTraceSource.rankTailOwnerSourceDataOfMargin PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop
variable {w : ℕ} {U : PreE7NonPairActionClass w}
namespace CFSGPrimitiveAffineFullTraceSource
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.CFSGPrimitiveAffineFullTraceSource hiding rankTailOwnerSourceDataOfMargin
variable [Nontrivial (Fin w)]
private noncomputable def coefficient
    (P : PrimitiveAffineProfile (preE7NonPairAction w U) (Fin w))
    (hprimitive : MulAction.IsPreprimitive
      (preE7NonPairAction w U) (Fin w))
    (x : Fin w) (C : P.ElementaryChart hprimitive)
    (T : FixedTargetCompositionTrace (P.complement x))
    (b : ℕ) : ℝ :=
  (Nat.card {N : Subgroup (preE7NonPairAction w U) // N.Normal} : ℝ) *
    (T.envelope.constant * (1 + (b : ℝ)) ^ T.envelope.polynomialDegree) *
    ((Nat.card C.V : ℝ) *
      Nat.card (groupCohomology.H1
        (P.complementRepresentation hprimitive C x)) + 1)

/-- The original-action source from the proved full Schur trace. -/
noncomputable def rankTailOwnerSourceDataOfMargin
    (hw : 5 ≤ w) (hw1024 : w ≤ 1024)
    (hprimitive : MulAction.IsPreprimitive
      (preE7NonPairAction w U) (Fin w))
    (P : PrimitiveAffineProfile (preE7NonPairAction w U) (Fin w))
    (x : Fin w) (C : P.ElementaryChart hprimitive)
    (T : FixedTargetCompositionTrace (P.complement x))
    (hmargin : preE7CharacterRho * w ≤
      ((evenWidth w : ℝ) - 2) / 8 -
        (fixedTargetCompositionGamma * T.envelope.abelianLength +
          P.bottomFullSlope)) : PreE7RankTailOwnerSourceData w U :=
  .ordinary .nsaprim (.semisimple
    ⟨by decide, by decide⟩
    ⟨actionCertificateOfMargin hw hw1024 hprimitive P x C T hmargin⟩)

end CFSGPrimitiveAffineFullTraceSource
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
