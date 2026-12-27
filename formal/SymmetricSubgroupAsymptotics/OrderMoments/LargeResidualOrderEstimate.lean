import SymmetricSubgroupAsymptotics.OrderMoments.LargeResidualOrderSecondary
import SymmetricSubgroupAsymptotics.OrderMoments.OutsideOrderPartition
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7PrimitiveBlockExhaustion
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7SemisimpleCompressionClosure
import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7Sns2MenuMass

/-!
# The weighted large residual sector

The weighted ratio of the large residual set has an order forward estimate
(`largeOrderRatio_orderForwardEstimate`). The catalogue covers the set, every entry has its
local row, and the main and secondary rows decay.

The classification of the primitive components gives every terminal action an owner source or a
weighted terminal row (`largeResidualTerminalData`). An owner source makes the terminal action
empty.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

open Non2UnipotentPrefixFiniteMenu OrderFrontierClosure

/-- The terminal row of a classified action: an owner, or its weighted terminal row. -/
noncomputable def terminalRowOfSource (lit : PreE7CharacterLiterature)
    (hgen : PermutationSubgroupGeneratorBound) (hM4 : GlobalMarkedC4MomentBound)
    {w : ℕ} {U : PreE7NonPairActionClass w}
    (D : LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7RankTailSourceOrYonedaTopData w U) :
    PreE7LargeResidualTerminalRow w U :=
  match D with
  | .inl S => .inl ⟨S.orderOwner lit hgen hM4⟩
  | .inr (.inl e) => e.elim
  | .inr (.inr c) => .inr c

/-- The terminal data of a classification of the primitive components. -/
noncomputable def largeResidualTerminalData (lit : PreE7CharacterLiterature)
    (hgen : PermutationSubgroupGeneratorBound) (hM4 : GlobalMarkedC4MomentBound)
    (hOuter : SemisimpleOuterFactorPermutationBound)
    (D : LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7PrimitiveComponentExhaustionData) :
    PreE7LargeResidualTerminalData := fun w t =>
  terminalRowOfSource lit hgen hM4
    (LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData
      hOuter
      (D.classify w t).toLocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData)

/-- The weighted large residual sector, from terminal data. -/
noncomputable def largeOrderRatio_orderForwardEstimate_of_terminal (s : ℕ)
    (lit : PreE7CharacterLiterature) (Residual : PreE7LargeResidualTerminalData)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (hLMM : LucchiniMenegazzoMorigiTransitiveCountInput)
    (hmass : PreE7Sns2NormalizedMenuMassBound) :
    OrderForwardEstimate s (OutsideOrderPartition.largeOrderRatio s) :=
  growingQuotientAdditive_orderForwardEstimate_of_secondary s
    (OutsideOrderPartition.largeOrderRatio s) (ρ := preE7CharacterRho) 3
    (largeResidualOrderD Residual s) (largeResidualOrderT lit Residual s)
    (largeResidualX lit Residual s) largeResidualA (largeResidualV Residual)
    (largeResidualEta Residual) (largeResidualDelta Residual) (largeResidualCutoff Residual)
    (largeResidualAlpha Residual) (largeResidualTheta Residual)
    (by norm_num [preE7CharacterRho]) (by norm_num [preE7CharacterRho]) (by omega)
    (largeResidualOrderD_nonneg Residual s) largeResidualA_pos
    (largeResidual_parameterBound Residual) (largeResidual_mainMass Residual hLMM s) hcoarse
    (largeResidual_secondary lit Residual s hcoarse hLMM hmass)
    (growingQuotientOrderAdditivePhysicalBound_of_local s (OutsideOrderPartition.largeOrderRatio s)
      3 (by omega) PreE7NoPairNoC3LargeResidualSubgroupSet preE7LargeResidualOrderAction
      preE7LargeResidualOrderPredicate _ _ _ _ _ _ _ _ _ _
      (Filter.Eventually.of_forall fun _ => le_rfl)
      preE7LargeResidualOrder_physical_cover
      (largeResidual_local_bound lit Residual s))

/-- The weighted large residual sector. -/
noncomputable def largeOrderRatio_orderForwardEstimate (s : ℕ)
    (lit : PreE7CharacterLiterature) (hgen : PermutationSubgroupGeneratorBound)
    (hM4 : GlobalMarkedC4MomentBound) (hOuter : SemisimpleOuterFactorPermutationBound)
    (D : LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7PrimitiveComponentExhaustionData)
    (hLMM : LucchiniMenegazzoMorigiTransitiveCountInput)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (hFS : FusariSpigaBinaryNormalSubgroupInput) :
    OrderForwardEstimate s (OutsideOrderPartition.largeOrderRatio s) :=
  largeOrderRatio_orderForwardEstimate_of_terminal s lit
    (largeResidualTerminalData lit hgen hM4 hOuter D) hcoarse hLMM
    (preE7Sns2_normalizedMenuMass hFS hOuter hLMM)

end SymmetricSubgroupAsymptotics.OrderMoments

end
