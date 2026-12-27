module

public import SymmetricSubgroupAsymptotics.Primitive.Wreath.ActualWreathCompressionTower

@[expose] public section

/-!
# Weighted sources: `ActualWreathCompressionTower`

The weighted large residual sector needs the classification sources of `ActualWreathCompressionTower`
with their per-source envelopes. This file repeats the declarations of `ActualWreathCompressionTower`
that build those sources, over the weighted source types. Every other declaration is
used from `ActualWreathCompressionTower`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
universe u
attribute [instance]
  ActualWreathCompressionState.groupA
  ActualWreathCompressionState.finiteA
  ActualWreathCompressionState.groupD
  ActualWreathCompressionState.finiteD
namespace ActualWreathCompressionState
open _root_.SymmetricSubgroupAsymptotics.ActualWreathCompressionState
variable {Q I : Type} [Group Q] [Fintype I] [Nonempty I]
  [MulAction Q I] [FaithfulSMul Q I]
end ActualWreathCompressionState
variable {Q I : Type} [Group Q] [Fintype I] [Nonempty I]
  [MulAction Q I] [FaithfulSMul Q I]
namespace ActualWreathCompressionTower
open _root_.SymmetricSubgroupAsymptotics.ActualWreathCompressionTower
end ActualWreathCompressionTower
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
