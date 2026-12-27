module

public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7PrimitiveBlockExhaustion
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7ActualBlockCompressionClosure
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure

@[expose] public section

/-!
# Weighted sources: `Non2PreE7PrimitiveBlockExhaustion`

The weighted large residual sector needs the classification sources of `Non2PreE7PrimitiveBlockExhaustion`
with their per-source envelopes. This file repeats the declarations of `Non2PreE7PrimitiveBlockExhaustion`
that build those sources, over the weighted source types. Every other declaration is
used from `Non2PreE7PrimitiveBlockExhaustion`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData
/-- Classification data after the abstract primitive/imprimitive dichotomy.
The source alternative always belongs to the original action.  In the
imprimitive branch only the compression certificate is local to the selected
minimal block component. -/
structure PreE7PrimitiveComponentExhaustionData where
  small : ∀ U : PreE7NonPairActionClass 4,
    PreE7RankTailSourceOrYonedaTopData 4 U
  primitive : ∀ w (U : PreE7NonPairActionClass w), 5 ≤ w →
    MulAction.IsPreprimitive (preE7NonPairAction w U) (Fin w) →
    PreE7PrimitiveCompressionCertificateData w U ⊕
      PreE7RankTailSourceOrYonedaTopData w U
  imprimitive : ∀ w (U : PreE7NonPairActionClass w), 5 ≤ w →
    (basePoint : Fin w) →
    (block : OriginalMinimalBlock
      (A := preE7NonPairAction w U) basePoint) →
    PrimitiveSemisimpleCompressionCertificate block.Component
        (Nat.card block.Fibre) ⊕
      PreE7RankTailSourceOrYonedaTopData w U

namespace PreE7PrimitiveComponentExhaustionData
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7PrimitiveComponentExhaustionData hiding classify imprimitive primitive small
/-- The primitive-component classifier constructs the exact final structural
alternative for every retained action.  The imprimitive proof uses an actual
minimal block of the original action and retains that block in the resulting
certificate. -/
noncomputable def classify
    (D : PreE7PrimitiveComponentExhaustionData)
    (w : ℕ) (t : PreE7NumericalTerminalIndex w) :
    PreE7PrimitiveCompressionOrSourceOrYonedaTopData w t.action := by
  by_cases hw : 5 ≤ w
  · by_cases hp : MulAction.IsPreprimitive
        (preE7NonPairAction w t.action) (Fin w)
    · exact match D.primitive w t.action hw hp with
      | .inl compression => .primitive compression
      | .inr source => .source source
    · letI : Nontrivial (Fin w) :=
        Fin.nontrivial_iff_two_le.mpr (by omega)
      let basePoint : Fin w := ⟨0, by omega⟩
      let block : OriginalMinimalBlock
          (A := preE7NonPairAction w t.action) basePoint :=
        Classical.choice (originalMinimalBlock_nonempty basePoint hp)
      exact match D.imprimitive w t.action hw basePoint block with
      | .inl compression => .imprimitive
          { width_lower := hw
            basePoint := basePoint
            block := block
            certificate := compression }
      | .inr source => .source source
  · have hwidth : w = 4 := by
      have := t.width_four
      omega
    subst w
    exact .source (D.small t.action)

end PreE7PrimitiveComponentExhaustionData
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
