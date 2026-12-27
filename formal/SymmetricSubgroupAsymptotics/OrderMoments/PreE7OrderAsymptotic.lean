import SymmetricSubgroupAsymptotics.OrderMoments.LargeResidualOrderEstimate
import SymmetricSubgroupAsymptotics.OrderMoments.C3CompleteOrderEstimate
import SymmetricSubgroupAsymptotics.OrderMoments.PacketOrderEstimate

/-!
# The weighted asymptotic from the pre-`E7` inputs

The three sectors outside the binary frontier, the regular-`C₃` family, the degree-three packet,
and the large residual, have order forward estimates. Together with the binary frontier they give
the weighted asymptotic `∑_{H ≤ S_n} |H|^s ~ B_s(n)` with an exponentially small relative error
(`orderMoment_asymptotic_of_preE7Inputs`).

The hypotheses are those of the count `T1_of_componentExhaustion_marked_of_sufficientHead`, with
the classification of the primitive components over the weighted source types.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

open Non2UnipotentPrefixFiniteMenu OrderFrontierClosure

/-- The weighted asymptotic of `∑_{H ≤ S_n} |H|^s`, from the inputs of the count. -/
theorem orderMoment_asymptotic_of_preE7Inputs (s : ℕ)
    (lit : PreE7CharacterLiterature) (hgen : PermutationSubgroupGeneratorBound)
    (hM4 : GlobalMarkedC4MomentBound)
    (hTracey : TraceyBinaryFormulaInput) (hExceptional : TraceyBinaryExceptionalThreeInput)
    (hChief : PrimitiveTernaryChiefWeightBound (fun r => r / 3))
    (hWeight : PrimitiveTernaryThreeTenthsWeightBound)
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (h18 : DegreeEighteenTernaryHeadBound)
    (hKP : KovacsPraegerAbelianizationBound)
    (hLMM : LucchiniMenegazzoMorigiTransitiveCountInput)
    (hOuter : SemisimpleOuterFactorPermutationBound)
    (D : LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7PrimitiveComponentExhaustionData)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (hFS : FusariSpigaBinaryNormalSubgroupInput) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      |orderMoment s n / weightedBenchmark s n - 1| ≤ A * (2 : ℝ) ^ (-c * (n : ℝ)) :=
  OutsideOrderPartition.orderMoment_asymptotic_of_sector_estimates hTracey hExceptional s
    (c3OrderEstimate hChief hWeight hindex published8 h18 hKP hOuter hcoarse s)
    (packetOrderEstimate hChief hWeight hindex published8 h18 s)
    (largeOrderRatio_orderForwardEstimate s lit hgen hM4 hOuter D hLMM hcoarse hFS)

end SymmetricSubgroupAsymptotics.OrderMoments

end
