
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeFour.PrimitiveAffineDegreeFourZeroCoreExhaustion
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeFour.PrimitiveAffineDegreeFourZeroCoreNumerics

/-!
# Weighted sources: `PrimitiveAffineDegreeFourZeroCoreExhaustion`

The weighted large residual sector needs the classification sources of `PrimitiveAffineDegreeFourZeroCoreExhaustion`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineDegreeFourZeroCoreExhaustion`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineDegreeFourZeroCoreExhaustion`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteCharacterIntervalNumerics PreE7CompleteCharacterIntervalNumerics.toRankTailSourceOrYonedaTop PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7DegreeTwoPairQuotientSummedEnvelope PreE7DegreeTwoPairQuotientSummedEnvelope.R PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.eta PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.finiteR PreE7DegreeTwoPairQuotientSummedEnvelope.groupR PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.summed PreE7DegreeTwoPairQuotientSummedEnvelope.theta PreE7DegreeTwoPairSummedSource PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_le_D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.delta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.eta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.parameters PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.summed PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.theta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.NumericalMargin PreE7DegreeTwoPairSummedSource.NumericalMargin.D PreE7DegreeTwoPairSummedSource.NumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.NumericalMargin.combinedEta PreE7DegreeTwoPairSummedSource.NumericalMargin.combined_summed PreE7DegreeTwoPairSummedSource.NumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.NumericalMargin.delta PreE7DegreeTwoPairSummedSource.NumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.NumericalMargin.parameters PreE7DegreeTwoPairSummedSource.NumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.NumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.R PreE7DegreeTwoPairSummedSource.action PreE7DegreeTwoPairSummedSource.action_injective PreE7DegreeTwoPairSummedSource.coldCoefficient PreE7DegreeTwoPairSummedSource.eta PreE7DegreeTwoPairSummedSource.exceptionalRaw PreE7DegreeTwoPairSummedSource.exceptionalScalar PreE7DegreeTwoPairSummedSource.finiteR PreE7DegreeTwoPairSummedSource.groupR PreE7DegreeTwoPairSummedSource.mainCoefficient PreE7DegreeTwoPairSummedSource.summed PreE7DegreeTwoPairSummedSource.theta PreE7DegreeTwoPairSummedSource.toResidualChoice PreE7DegreeTwoPairSummedSource.toResidualChoiceAdditive PreE7DegreeTwoPairSummedSource.v PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PrimitiveAffineCyclicSource.toRankTailOwnerSource PrimitiveAffineDegreeNineCentralSource.toRankTailOwnerSource PrimitiveAffineDegreeTwentyFiveCentralSource.toRankTailOwnerSource PrimitiveAffineDimensionOrderTailSource.toRankTailOwnerSource PrimitiveAffineImprimitiveBlockTransfer.ComponentSource PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientSourceData PrimitiveAffineImprimitiveBlockTransfer.DegreeThreeSignedQuotientSourceData.source PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData.consume PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData.residualSource PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData.source PrimitiveAffineImprimitiveBlockTransfer.degreeFiveFourTranslationSource PrimitiveAffineImprimitiveBlockTransfer.degreeFourZeroCoreExceptionalExhaustion PrimitiveAffineImprimitiveBlockTransfer.degreeFourZeroCoreSource_of_binaryPower PrimitiveAffineImprimitiveBlockTransfer.degreeFourZeroCoreSource_of_capacity PrimitiveAffineImprimitiveBlockTransfer.degreeFourZeroCoreSource_of_jointCapacity PrimitiveAffineImprimitiveBlockTransfer.degreeFourZeroCoreSource_of_oddPrime PrimitiveAffineImprimitiveBlockTransfer.degreeThreeEightTranslationSource PrimitiveAffineImprimitiveBlockTransfer.prependSignedQuotientSummedSource PrimitiveAffineImprimitiveBlockTransfer.topTranslationLayerSource PrimitiveAffineImprimitiveBlockTransfer.translationLayerSource PrimitiveAffineImprimitiveBlockTransfer.translationLayerSourceOver PrimitiveAffineMediumOddSource.primitiveAffineMediumOdd_rankTailOwnerSourceData PrimitiveAffineMediumOddSource.source121 PrimitiveAffineMediumOddSource.source125 PrimitiveAffineMediumOddSource.source169 PrimitiveAffineMediumOddSource.source243 PrimitiveAffineMediumOddSource.source289 PrimitiveAffineNonsolubleSource.rankTailOwnerSourceDataOfMargin PrimitiveAffineOrderTailSource.toRankTailOwnerSource PrimitiveAffinePrimeDegreeSource.cyclicOwner PrimitiveAffineSolubleOddOrderSource.toRankTailOwnerSource PrimitiveAffineSolubleSource.toRankTailOwnerSource RelativeCompleteSourceEnvelope.toRankTailSourceOrYonedaTopOfMargin preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop primitiveAffineEvenSoluble_rankTailOwnerSourceData primitiveAffineLarge_rankTailOwnerSourceData primitiveAffinePrimeDegree_rankTailOwnerSourceData primitiveAffineSolubleSmallCentral_rankTailOwnerSourceData
namespace PrimitiveAffineImprimitiveBlockTransfer
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer hiding ComponentSource DegreeThreeSignedQuotientSourceData DegreeThreeSignedQuotientSourceData.source PreE7PrimitiveAffineExceptionalCellConsumerData PreE7PrimitiveAffineExceptionalCellConsumerData.consume PreE7PrimitiveAffineExceptionalCellConsumerData.residualSource PreE7PrimitiveAffineImprimitiveComponentSourceData PreE7PrimitiveAffineImprimitiveComponentSourceData.source degreeFiveFourTranslationSource degreeFourZeroCoreExceptionalExhaustion degreeFourZeroCoreSource_of_binaryPower degreeFourZeroCoreSource_of_capacity degreeFourZeroCoreSource_of_jointCapacity degreeFourZeroCoreSource_of_oddPrime degreeThreeEightTranslationSource prependSignedQuotientSummedSource topTranslationLayerSource translationLayerSource translationLayerSourceOver
variable {w : ℕ} {U : PreE7NonPairActionClass w}
  {basePoint : Fin w}
  (block : OriginalMinimalBlock
    (A := preE7NonPairAction w U) basePoint)
  (P : PrimitiveAffineProfile block.Component block.Fibre)
  [Nontrivial block.Fibre]
private abbrev blocks := Nat.card block.Points

/-- An odd prime divisor of the actual block count supplies the required
`2s/3` capacity on the zero-core branch. -/
noncomputable def degreeFourZeroCoreSource_of_oddPrime
    (hTraceyHalf : TraceyAffineHalfInducedModuleInput)
    (hTraceyLog : TraceyAffineInducedModuleInput)
    (hTraceyRefined : TraceyRefinedInducedModuleInput)
    (hTraceyPerm : TraceyPermutationGeneratorInput)
    (hr : Nat.card block.Fibre = 4)
    (hD : degreeFourTernaryCore block P = ⊥)
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hdiv : q ∣ blocks block) :
    PreE7RankTailSourceOrYonedaTopData w U := by
  apply degreeFourZeroCoreSource_of_capacity block P hTraceyHalf hTraceyLog
    hTraceyRefined hTraceyPerm hr hD
  intro H href
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have h := href.primeTo q 1 hq hq2 (by norm_num) (by simpa using! hdiv)
  calc
    H ≤ (2 : ℝ) * blocks block / q := by simpa using! h
    _ ≤ (2 : ℝ) * blocks block / 3 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (by exact_mod_cast hq3)

/-- A binary block count `2^e` supplies the required capacity from exponent
five onward. -/
noncomputable def degreeFourZeroCoreSource_of_binaryPower
    (hTraceyHalf : TraceyAffineHalfInducedModuleInput)
    (hTraceyLog : TraceyAffineInducedModuleInput)
    (hTraceyRefined : TraceyRefinedInducedModuleInput)
    (hTraceyPerm : TraceyPermutationGeneratorInput)
    (hr : Nat.card block.Fibre = 4)
    (hD : degreeFourTernaryCore block P = ⊥)
    (e : ℕ) (he : 5 ≤ e) (hs : blocks block = 2 ^ e) :
    PreE7RankTailSourceOrYonedaTopData w U := by
  apply degreeFourZeroCoreSource_of_capacity block P hTraceyHalf hTraceyLog
    hTraceyRefined hTraceyPerm hr hD
  intro H href
  have he1 : 1 ≤ e := by omega
  have h := href.primePower 2 e Nat.prime_two he1 hs
  have hmiddleNat := binary_middle_le_five_sixteenths e he
  have hmiddle : (e.choose (e / 2) : ℝ) / (2 : ℝ) ^ e ≤ 5 / 16 := by
    have hcast : (16 : ℝ) * e.choose (e / 2) ≤ 5 * (2 : ℝ) ^ e := by
      exact_mod_cast hmiddleNat
    have hpow : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
    apply (div_le_iff₀ hpow).2
    nlinarith
  calc
    H ≤ (2 : ℝ) * blocks block * e.choose (e / 2) / (2 : ℝ) ^ e := by
      simpa only [Nat.reduceSubDiff, Nat.mul_one] using! h
    _ = ((2 : ℝ) * blocks block) *
        ((e.choose (e / 2) : ℝ) / (2 : ℝ) ^ e) := by ring
    _ ≤ ((2 : ℝ) * blocks block) * (5 / 16 : ℝ) :=
      mul_le_mul_of_nonneg_left hmiddle (by positivity)
    _ ≤ (2 : ℝ) * blocks block / 3 := by
      have hs0 : (0 : ℝ) ≤ blocks block := by positivity
      nlinarith

/-- Exhaust the old degree-four capacity menu on the zero-core branch,
leaving only the four finite power-of-two frames. -/
noncomputable def degreeFourZeroCoreExceptionalExhaustion
    (hTraceyHalf : TraceyAffineHalfInducedModuleInput)
    (hTraceyLog : TraceyAffineInducedModuleInput)
    (hTraceyRefined : TraceyRefinedInducedModuleInput)
    (hTraceyPerm : TraceyPermutationGeneratorInput)
    (hr : Nat.card block.Fibre = 4)
    (hD : degreeFourTernaryCore block P = ⊥)
    (hs : ComponentSource.IsDegreeFourTwentyFourExceptionalBlockCount
      (blocks block)) :
    PreE7RankTailSourceOrYonedaTopData w U ⊕
      PLift (IsDegreeFourZeroCoreResidualBlockCount (blocks block)) := by
  by_cases hbinary : ∃ a : ℕ, 1 ≤ a ∧ a ≤ 8 ∧ blocks block = 2 ^ a
  · let a := Classical.choose hbinary
    have ha := Classical.choose_spec hbinary
    change 1 ≤ a ∧ a ≤ 8 ∧ blocks block = 2 ^ a at ha
    by_cases ha5 : 5 ≤ a
    · exact .inl (degreeFourZeroCoreSource_of_binaryPower block P
        hTraceyHalf hTraceyLog hTraceyRefined hTraceyPerm hr hD
        a ha5 ha.2.2)
    · have ha4 : a ≤ 4 := by omega
      have hsres : IsDegreeFourZeroCoreResidualBlockCount (blocks block) := by
        rw [ha.2.2]
        have ha1 : 1 ≤ a := ha.1
        interval_cases a <;>
          norm_num [IsDegreeFourZeroCoreResidualBlockCount]
      exact .inr ⟨hsres⟩
  by_cases hthree : ∃ a : ℕ, a ≤ 10 ∧ blocks block = 3 * 2 ^ a
  · let a := Classical.choose hthree
    have ha := Classical.choose_spec hthree
    exact .inl (degreeFourZeroCoreSource_of_oddPrime block P
      hTraceyHalf hTraceyLog hTraceyRefined hTraceyPerm hr hD
      3 (by norm_num) (by norm_num) (by
        rw [ha.2]
        exact dvd_mul_right 3 (2 ^ a)))
  by_cases h5 : blocks block = 5
  · exact .inl (degreeFourZeroCoreSource_of_oddPrime block P
      hTraceyHalf hTraceyLog hTraceyRefined hTraceyPerm hr hD
      5 (by norm_num) (by norm_num) (by rw [h5]))
  by_cases h10 : blocks block = 10
  · exact .inl (degreeFourZeroCoreSource_of_oddPrime block P
      hTraceyHalf hTraceyLog hTraceyRefined hTraceyPerm hr hD
      5 (by norm_num) (by norm_num) (by rw [h10]; norm_num))
  by_cases h15 : blocks block = 15
  · exact .inl (degreeFourZeroCoreSource_of_oddPrime block P
      hTraceyHalf hTraceyLog hTraceyRefined hTraceyPerm hr hD
      3 (by norm_num) (by norm_num) (by rw [h15]; norm_num))
  by_cases h20 : blocks block = 20
  · exact .inl (degreeFourZeroCoreSource_of_oddPrime block P
      hTraceyHalf hTraceyLog hTraceyRefined hTraceyPerm hr hD
      5 (by norm_num) (by norm_num) (by rw [h20]; norm_num))
  by_cases h30 : blocks block = 30
  · exact .inl (degreeFourZeroCoreSource_of_oddPrime block P
      hTraceyHalf hTraceyLog hTraceyRefined hTraceyPerm hr hD
      3 (by norm_num) (by norm_num) (by rw [h30]; norm_num))
  by_cases h60 : blocks block = 60
  · exact .inl (degreeFourZeroCoreSource_of_oddPrime block P
      hTraceyHalf hTraceyLog hTraceyRefined hTraceyPerm hr hD
      3 (by norm_num) (by norm_num) (by rw [h60]; norm_num))
  · exfalso
    rcases hs with hpair | h5' | h10' | h15' | h20' | h30' | h60'
    · exact hpair.elim hbinary hthree
    · exact h5 h5'
    · exact h10 h10'
    · exact h15 h15'
    · exact h20 h20'
    · exact h30 h30'
    · exact h60 h60'

end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
