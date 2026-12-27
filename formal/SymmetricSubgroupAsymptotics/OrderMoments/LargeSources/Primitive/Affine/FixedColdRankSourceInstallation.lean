
import SymmetricSubgroupAsymptotics.Primitive.Affine.FixedColdRankSourceInstallation
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairSummedSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Binary.BinaryRankTailOrderExceptional

/-!
# Weighted sources: `FixedColdRankSourceInstallation`

The weighted large residual sector needs the classification sources of `FixedColdRankSourceInstallation`
with their per-source envelopes. This file repeats the declarations of `FixedColdRankSourceInstallation`
that build those sources, over the weighted source types. Every other declaration is
used from `FixedColdRankSourceInstallation`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.FixedColdRankSourceInstallation
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding FixedColdRankSourceInstallation.numericalMargin PreE7CompleteSourceNumericalData PreE7DegreeTwoPairQuotientSummedEnvelope PreE7DegreeTwoPairQuotientSummedEnvelope.R PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.eta PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.finiteR PreE7DegreeTwoPairQuotientSummedEnvelope.groupR PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.summed PreE7DegreeTwoPairQuotientSummedEnvelope.theta PreE7DegreeTwoPairSummedSource PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_le_D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.delta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.eta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.parameters PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.summed PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.theta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.NumericalMargin PreE7DegreeTwoPairSummedSource.NumericalMargin.D PreE7DegreeTwoPairSummedSource.NumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.NumericalMargin.combinedEta PreE7DegreeTwoPairSummedSource.NumericalMargin.combined_summed PreE7DegreeTwoPairSummedSource.NumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.NumericalMargin.delta PreE7DegreeTwoPairSummedSource.NumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.NumericalMargin.parameters PreE7DegreeTwoPairSummedSource.NumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.NumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.R PreE7DegreeTwoPairSummedSource.action PreE7DegreeTwoPairSummedSource.action_injective PreE7DegreeTwoPairSummedSource.coldCoefficient PreE7DegreeTwoPairSummedSource.eta PreE7DegreeTwoPairSummedSource.exceptionalRaw PreE7DegreeTwoPairSummedSource.exceptionalScalar PreE7DegreeTwoPairSummedSource.finiteR PreE7DegreeTwoPairSummedSource.groupR PreE7DegreeTwoPairSummedSource.mainCoefficient PreE7DegreeTwoPairSummedSource.summed PreE7DegreeTwoPairSummedSource.theta PreE7DegreeTwoPairSummedSource.toResidualChoice PreE7DegreeTwoPairSummedSource.toResidualChoiceAdditive PreE7DegreeTwoPairSummedSource.v PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleDirectCompleteSourceData PreE7SmallAdditiveData
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.FixedColdRankSourceInstallation hiding numericalMargin
variable {w : ℕ} {U : PreE7NonPairActionClass w}
/-- A fixed factorial rank-tail loss is harmless after the original
physical pointing. This keeps the complete raw source visible. -/
def numericalMargin
    (S : PreE7DegreeTwoPairSummedSource w U)
    (h k l L : ℕ) (hw : w=2*h) (hh : 6≤h) (hwidth : w≤12288)
    (eta delta cutoff alpha : ℝ)
    (hmain : S.mainCoefficient=(2 : ℝ)^L)
    (hcold : S.coldCoefficient=fun _ => 0)
    (heta : S.eta=eta) (htheta : S.theta=0)
    (hraw : S.exceptionalRaw=BinaryKernelRankTailNumerics.raw ((2 : ℝ)^l) k)
    (hparams : PreE7CharacterEntryParameters preE7CharacterRho w S.v eta delta cutoff alpha 0)
    (hgrowth : ∀ b : ℕ,(2 : ℝ)^L ≤
      (2 : ℝ)^(16*(w : ℝ)*Real.log ((w+b+2 : ℕ) : ℝ)^2)) : S.NumericalMargin where
  D := fun _ => (2 : ℝ)^L
  combinedEta := eta
  delta := delta
  cutoff := cutoff
  alpha := alpha
  alpha_eq := hparams.cold_slope
  D_nonneg := fun _ => pow_nonneg (by norm_num) _
  width_upper := hwidth
  parameters := hparams
  total_growth := hgrowth
  combined_summed := by
    intro b P
    have hs := S.summed b P
    simpa only [hmain,hcold,heta,htheta] using! hs
  exceptional := by
    intro hc
    let a : ℝ := Nat.card (Subgroup.normalizer
      (preE7NonPairAction w U : Set (Equiv.Perm (Fin w))))
    have ha : 1≤a := by
      dsimp only [a]
      exact_mod_cast Nat.succ_le_of_lt (Nat.card_pos (α := Subgroup.normalizer
        (preE7NonPairAction w U : Set (Equiv.Perm (Fin w)))))
    have heq : S.exceptionalScalar=BinaryKernelRankTailNumerics.pointed h a ((2 : ℝ)^l) k := by
      funext b
      change growingQuotientNormalizedPointing b w a*S.exceptionalRaw b=
        growingQuotientNormalizedPointing b (2*h) a*
          BinaryKernelRankTailNumerics.raw ((2 : ℝ)^l) k b
      rw [congrFun hraw b]
      exact congrArg (fun v => growingQuotientNormalizedPointing b v a*
        BinaryKernelRankTailNumerics.raw ((2 : ℝ)^l) k b) hw
    rw [heq]
    exact BinaryKernelRankTailNumerics.exponentialBound hc h k hh a _ ha
      (pow_nonneg (by norm_num) _)
  combined_weightedSummed := by
    intro b P W
    have hs := S.weightedSummed b P W
    simpa only [hmain,hcold,heta,htheta] using! hs
  rawExceptional := fun hc t =>
    binaryRankTail_rawExceptional S h k ((2 : ℝ)^l) hw.symm hh (pow_nonneg (by norm_num) _)
      hraw hc t

end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.FixedColdRankSourceInstallation
