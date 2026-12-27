module

public import SymmetricSubgroupAsymptotics.Primitive.RelativeCompleteSourceEnvelope

@[expose] public section

/-!
# Weighted sources: `RelativeCompleteSourceEnvelope`

The weighted large residual sector adds methods to some types of `RelativeCompleteSourceEnvelope`. This file
names those types inside the weighted namespace (`abbrev`), so that a method call on a
value of such a type finds the weighted method. Every other declaration is used from
`RelativeCompleteSourceEnvelope`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
/-- The old type `RelativeCompleteSourceEnvelope`. Its weighted methods live in this namespace. -/
abbrev RelativeCompleteSourceEnvelope := @_root_.SymmetricSubgroupAsymptotics.RelativeCompleteSourceEnvelope

attribute [instance]
  RelativeCompleteSourceEnvelope.groupR
  RelativeCompleteSourceEnvelope.finiteR
namespace RelativeCompleteSourceEnvelope
open _root_.SymmetricSubgroupAsymptotics.RelativeCompleteSourceEnvelope
end RelativeCompleteSourceEnvelope
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
