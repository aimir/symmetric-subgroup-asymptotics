
import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7S3ExceptionalEnvelope

/-!
# Weighted sources: `Non2PreE7S3ExceptionalEnvelope`

The weighted large residual sector adds methods to some types of `Non2PreE7S3ExceptionalEnvelope`. This file
names those types inside the weighted namespace (`abbrev`), so that a method call on a
value of such a type finds the weighted method. Every other declaration is used from
`Non2PreE7S3ExceptionalEnvelope`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteSourceNumericalData PreE7S3ExceptionalSource PreE7SemisimpleCompleteSourceData PreE7SemisimpleDirectCompleteSourceData
/-- The old type `PreE7S3ExceptionalSource`. Its weighted methods live in this namespace. -/
abbrev PreE7S3ExceptionalSource := @_root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7S3ExceptionalSource

namespace PreE7S3ExceptionalSource
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7S3ExceptionalSource
variable {w : ℕ} {i : PreE7NonPairActionClass w}
  (S : PreE7S3ExceptionalSource w i)
include S
end PreE7S3ExceptionalSource
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
