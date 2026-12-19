module

public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7ActualBlockCompression
public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7LocalSemisimpleCompression
public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7SemisimpleCompressionClosure
public import SymmetricSubgroupAsymptotics.Primitive.PrimitiveSemisimpleCompressionProfile

@[expose] public section

/-!
# T1 from local exact-block compression

The structural compression alternative is now stated entirely on an actual
minimal block.  Its global wreath embedding, full-component property,
semisimple normal intersection and faithful quotient action are theorems.
Only the local primitive component quotient remains in the certificate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu

/-- Exact structural obligation after the actual block-system construction:
either a local compression certificate on one original minimal block, or an
already integrated source/Yoneda-top certificate. -/
abbrev PreE7ActualBlockCompressionOrSourceOrYonedaTopData
    (w : ℕ) (U : PreE7NonPairActionClass w) :=
  PreE7OriginalMinimalBlockCompressionData w U ⊕
    PreE7RankTailSourceOrYonedaTopData w U

/-- Actual block data construct the global compression witness; the other
branch is unchanged. -/
noncomputable def
    PreE7ActualBlockCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData
    {w : ℕ} {U : PreE7NonPairActionClass w}
    (D : PreE7ActualBlockCompressionOrSourceOrYonedaTopData w U) :
    PreE7CompressionOrSourceOrYonedaTopData w U :=
  match D with
  | .inl block => .inl block.toSemisimpleCompressionData
  | .inr source => .inr source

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
end SymmetricSubgroupAsymptotics

end
