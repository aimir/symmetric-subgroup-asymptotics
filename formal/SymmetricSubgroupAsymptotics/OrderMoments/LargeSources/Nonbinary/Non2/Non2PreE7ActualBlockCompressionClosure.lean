module

public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7ActualBlockCompressionClosure
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7SemisimpleCompression
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7SemisimpleCompressionClosure

@[expose] public section

/-!
# Weighted sources: `Non2PreE7ActualBlockCompressionClosure`

The weighted large residual sector needs the classification sources of `Non2PreE7ActualBlockCompressionClosure`
with their per-source envelopes. This file repeats the declarations of `Non2PreE7ActualBlockCompressionClosure`
that build those sources, over the weighted source types. Every other declaration is
used from `Non2PreE7ActualBlockCompressionClosure`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData
/-- Final local structural alternatives.  Primitive actions use their own
local quotient; imprimitive actions use one actual minimal block; all affine,
soluble and exceptional branches may instead supply an already integrated
source or the terminal Yoneda family. -/
inductive PreE7LocalCompressionOrSourceOrYonedaTopData
    (w : ℕ) (U : PreE7NonPairActionClass w) : Type 1 where
  | primitive (data : PreE7PrimitiveLocalCompressionData w U)
  | imprimitive (data : PreE7OriginalMinimalBlockLocalCompressionData w U)
  | source (data : PreE7RankTailSourceOrYonedaTopData w U)

/-- Every local structural alternative enters the already checked global
compression/source frontier. -/
noncomputable def
    PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData
    {w : ℕ} {U : PreE7NonPairActionClass w}
    (D : PreE7LocalCompressionOrSourceOrYonedaTopData w U) :
    PreE7CompressionOrSourceOrYonedaTopData w U :=
  match D with
  | .primitive data => .inl data.toSemisimpleCompressionData
  | .imprimitive data => .inl data.toSemisimpleCompressionData
  | .source data => .inr data

/-- Primitive-socle-facing final alternatives.  The uniform branches retain
the factor count, least index and outer order; only the bounded almost-simple
branch uses a direct finite certificate. -/
inductive PreE7PrimitiveCompressionOrSourceOrYonedaTopData
    (w : ℕ) (U : PreE7NonPairActionClass w) : Type 1 where
  | primitive (data : PreE7PrimitiveCompressionCertificateData w U)
  | imprimitive
      (data : PreE7OriginalMinimalBlockCompressionCertificateData w U)
  | source (data : PreE7RankTailSourceOrYonedaTopData w U)

noncomputable def
    PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData
    {w : ℕ} {U : PreE7NonPairActionClass w}
    (D : PreE7PrimitiveCompressionOrSourceOrYonedaTopData w U) :
    PreE7LocalCompressionOrSourceOrYonedaTopData w U :=
  match D with
  | .primitive data => .primitive data.toPrimitiveLocalCompressionData
  | .imprimitive data => .imprimitive data.toLocalCompressionData
  | .source data => .source data

end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
