
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeFour.PrimitiveAffineDegreeFourFiveCharacterIntervalSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7CompleteCharacterIntervalSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7OrdinaryNumericalInstances
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure

/-!
# Weighted sources: `PrimitiveAffineDegreeFourFiveCharacterIntervalSource`

The weighted large residual sector needs the classification sources of `PrimitiveAffineDegreeFourFiveCharacterIntervalSource`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineDegreeFourFiveCharacterIntervalSource`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineDegreeFourFiveCharacterIntervalSource`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteCharacterIntervalNumerics PreE7CompleteCharacterIntervalNumerics.toRankTailSourceOrYonedaTop PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PrimitiveAffineCyclicSource.toRankTailOwnerSource PrimitiveAffineDegreeNineCentralSource.toRankTailOwnerSource PrimitiveAffineDegreeTwentyFiveCentralSource.toRankTailOwnerSource PrimitiveAffineDimensionOrderTailSource.toRankTailOwnerSource PrimitiveAffineImprimitiveBlockTransfer.ComponentSource PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData.consume PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineExceptionalCellConsumerData.residualSource PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData PrimitiveAffineImprimitiveBlockTransfer.PreE7PrimitiveAffineImprimitiveComponentSourceData.source PrimitiveAffineImprimitiveBlockTransfer.boundedCompleteCharacterSource PrimitiveAffineImprimitiveBlockTransfer.degreeFiveCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeFiveFourTranslationSource PrimitiveAffineImprimitiveBlockTransfer.degreeFourCharacterIntervalSource PrimitiveAffineImprimitiveBlockTransfer.degreeThreeEightTranslationSource PrimitiveAffineImprimitiveBlockTransfer.topTranslationLayerSource PrimitiveAffineImprimitiveBlockTransfer.translationLayerSource PrimitiveAffineMediumOddSource.primitiveAffineMediumOdd_rankTailOwnerSourceData PrimitiveAffineMediumOddSource.source121 PrimitiveAffineMediumOddSource.source125 PrimitiveAffineMediumOddSource.source169 PrimitiveAffineMediumOddSource.source243 PrimitiveAffineMediumOddSource.source289 PrimitiveAffineNonsolubleSource.rankTailOwnerSourceDataOfMargin PrimitiveAffineOrderTailSource.toRankTailOwnerSource PrimitiveAffinePrimeDegreeSource.cyclicOwner PrimitiveAffineSolubleOddOrderSource.toRankTailOwnerSource PrimitiveAffineSolubleSource.toRankTailOwnerSource RelativeCompleteSourceEnvelope.toRankTailSourceOrYonedaTopOfMargin preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop primitiveAffineEvenSoluble_rankTailOwnerSourceData primitiveAffineLarge_rankTailOwnerSourceData primitiveAffinePrimeDegree_rankTailOwnerSourceData primitiveAffineSolubleSmallCentral_rankTailOwnerSourceData
namespace PrimitiveAffineImprimitiveBlockTransfer
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer hiding ComponentSource PreE7PrimitiveAffineExceptionalCellConsumerData PreE7PrimitiveAffineExceptionalCellConsumerData.consume PreE7PrimitiveAffineExceptionalCellConsumerData.residualSource PreE7PrimitiveAffineImprimitiveComponentSourceData PreE7PrimitiveAffineImprimitiveComponentSourceData.source boundedCompleteCharacterSource degreeFiveCharacterIntervalSource degreeFiveFourTranslationSource degreeFourCharacterIntervalSource degreeThreeEightTranslationSource topTranslationLayerSource translationLayerSource
private abbrev LiteralNormalAxis45 (G : Type) [Group G] :=
  {N : Subgroup G // N.Normal}

variable {w : ℕ} {U : PreE7NonPairActionClass w}
  {basePoint : Fin w}
  (block : OriginalMinimalBlock
    (A := preE7NonPairAction w U) basePoint)
  (P : PrimitiveAffineProfile block.Component block.Fibre)
  [Nontrivial block.Fibre]
private theorem logb_two_five_lt_seven_thirds :
    Real.logb 2 5 < (7 : ℝ) / 3 := by
  have hp : (5 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (7 : ℕ) := by norm_num
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < (5 : ℝ) ^ (3 : ℕ)) hp
  simp only [Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2 (by
    simpa only [mul_comm] using! hlog)

noncomputable def boundedCompleteCharacterSource
    (D : CompleteCharacterIntervalData (preE7NonPairAction w U))
    (lit : PreE7CharacterLiterature)
    (family : PreE7NoPairNoC3EarlierOwnerFamily)
    (hmargin : preE7CharacterRho * w ≤
      ((evenWidth w : ℝ) -
        (boundedCharacterSourceDegree D : ℕ)) / 8)
    (htheta : D.theta ≤ preE7CharacterWindow w)
    (hwidth : w ≤ 12288) :
    PreE7RankTailSourceOrYonedaTopData w U :=
  .inl (.ordinary family (.package
    (_root_.SymmetricSubgroupAsymptotics.OrderMoments.PreE7EarlierOrderPackage.ofCompleteSourceBase
      (boundedCompleteCharacterCertificate D lit family)
      (boundedCompleteCharacterNumericalPackage D lit family hmargin htheta hwidth) rfl)))

/-- Final degree-four source.  Its literal finite tail constant is paid by
the global bounded-width maximum, exactly once for the finite affine-frame
band `s ≤ 3072`. -/
noncomputable def degreeFourCharacterIntervalSource
    (hZmud : ZmudFaithfulCharacterTupleInput)
    (lit : PreE7CharacterLiterature)
    (family : PreE7NoPairNoC3EarlierOwnerFamily)
    (hgenerators : ∀ N : LiteralNormalAxis45
        (preE7NonPairAction w U),
      ¬ E block P ≤ N.1 →
        SocleNormalGeneratorBound (preE7NonPairAction w U ⧸ N.1)
          (degreeFourSocleSlots (Nat.card block.Points)))
    (hr : Nat.card block.Fibre = 4)
    (hs : 2 ≤ Nat.card block.Points)
    (hsUpper : Nat.card block.Points ≤ 3072) :
    PreE7RankTailSourceOrYonedaTopData w U := by
  let D := degreeFourCompleteCharacterInterval block P hZmud hgenerators
  apply boundedCompleteCharacterSource D lit family
  · change preE7CharacterRho * w ≤
      ((evenWidth w : ℝ) - (max 2 (quotientDegree block) : ℕ)) / 8
    let s := Nat.card block.Points
    have hwNat : w = 4 * s := by
      calc
        w = Nat.card block.Fibre * Nat.card block.Points := width_eq block
        _ = 4 * s := by rw [hr]
    have heven : evenWidth w = evenWidth (4 * s) :=
      congrArg evenWidth hwNat
    have hq : max 2 (quotientDegree block) = max 2 (3 * s) := by
      rw [degreeFour_quotientDegree_eq_three_mul block hr]
    calc
      preE7CharacterRho * (w : ℝ) =
          preE7CharacterRho * (4 * s : ℕ) := by rw [hwNat]
      _ ≤ ((evenWidth (4 * s) : ℝ) - (max 2 (3 * s) : ℕ)) / 8 :=
        by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using!
            degreeFour_comparator_margin_of_width s hs
      _ = ((evenWidth w : ℝ) - (max 2 (quotientDegree block) : ℕ)) / 8 := by
        rw [heven, hq]
  · change (degreeFourSocleSlots (Nat.card block.Points) : ℝ) *
      (Real.logb 2 5 / 3) ≤ preE7CharacterWindow w
    let s := Nat.card block.Points
    have hwNat : w = 4 * s := by
      calc
        w = Nat.card block.Fibre * Nat.card block.Points := width_eq block
        _ = 4 * s := by rw [hr]
    have hwindow : preE7CharacterWindow w =
        preE7CharacterWindow (4 * s) :=
      congrArg preE7CharacterWindow hwNat
    exact (degreeFour_theta_window_of_width s hs).trans_eq hwindow.symm
  · calc
      w = 4 * Nat.card block.Points := by
        calc
          w = Nat.card block.Fibre * Nat.card block.Points := width_eq block
          _ = 4 * Nat.card block.Points := by rw [hr]
      _ ≤ 4 * 3072 := Nat.mul_le_mul_left 4 hsUpper
      _ = 12288 := by norm_num

/-- Final degree-five source, with its finite coefficient paid once by the
global bounded-width envelope. -/
noncomputable def degreeFiveCharacterIntervalSource
    (hZmud : ZmudFaithfulCharacterTupleInput)
    (lit : PreE7CharacterLiterature)
    (family : PreE7NoPairNoC3EarlierOwnerFamily)
    (hTraceyHalf : TraceyAffineHalfInducedModuleInput)
    (hTraceyPerm : TraceyPermutationGeneratorInput)
    (hr : Nat.card block.Fibre = 5)
    (hs : Nat.card block.Points = 2 ∨ Nat.card block.Points = 3)
    (i₀ : block.Points) :
    PreE7RankTailSourceOrYonedaTopData w U := by
  letI : Nontrivial block.Fibre :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hr]; norm_num)
  let hgenerators := degreeFive_retainedSocleGeneratorMenu
    hTraceyHalf hTraceyPerm block P hr hs i₀
  let D := degreeFiveCompleteCharacterInterval block P hZmud hgenerators
  apply boundedCompleteCharacterSource D lit family
  · change preE7CharacterRho * w ≤
      ((evenWidth w : ℝ) - (max 2 (quotientDegree block) : ℕ)) / 8
    have hw := width_eq block
    have hq := degreeFive_quotientDegree_eq_four_mul block hr
    rcases hs with hs | hs
    · have hw10 : w = 10 := by
        calc
          w = Nat.card block.Fibre * Nat.card block.Points := hw
          _ = 5 * 2 := by rw [hr, hs]
          _ = 10 := by norm_num
      have hq8 : quotientDegree block = 8 := by rw [hq, hs]
      have heven : evenWidth w = evenWidth 10 := congrArg evenWidth hw10
      rw [heven, hq8]
      norm_num [hw10, preE7CharacterRho, evenWidth, halfDegree]
    · have hw15 : w = 15 := by
        calc
          w = Nat.card block.Fibre * Nat.card block.Points := hw
          _ = 5 * 3 := by rw [hr, hs]
          _ = 15 := by norm_num
      have hq12 : quotientDegree block = 12 := by rw [hq, hs]
      have heven : evenWidth w = evenWidth 15 := congrArg evenWidth hw15
      rw [heven, hq12]
      norm_num [hw15, preE7CharacterRho, evenWidth, halfDegree]
  · have htheta :
        Real.logb 2 5 / 3 ≤ preE7CharacterWindow w := by
      have hw := width_eq block
      have hlog := logb_two_five_lt_seven_thirds
      rcases hs with hs | hs
      · have hw10 : w = 10 := by
          calc
            w = Nat.card block.Fibre * Nat.card block.Points := hw
            _ = 5 * 2 := by rw [hr, hs]
            _ = 10 := by norm_num
        have hwindow : preE7CharacterWindow w =
            preE7CharacterWindow 10 := congrArg preE7CharacterWindow hw10
        rw [hwindow]
        norm_num [preE7CharacterWindow, preE7CharacterRho,
          halfDegree] at hlog ⊢
        linarith
      · have hw15 : w = 15 := by
          calc
            w = Nat.card block.Fibre * Nat.card block.Points := hw
            _ = 5 * 3 := by rw [hr, hs]
            _ = 15 := by norm_num
        have hwindow : preE7CharacterWindow w =
            preE7CharacterWindow 15 := congrArg preE7CharacterWindow hw15
        rw [hwindow]
        norm_num [preE7CharacterWindow, preE7CharacterRho,
          halfDegree] at hlog ⊢
        linarith
    simpa only [D, degreeFiveCompleteCharacterInterval,
      SocleGeneratorCharacterIntervalData.toCompleteCharacterIntervalData_theta,
      degreeFiveSocleGeneratorInterval, Nat.cast_one, one_mul] using! htheta
  · have hw := width_eq block
    rcases hs with hs | hs
    · calc
        w = 5 * 2 := by simpa only [hr, hs] using! hw
        _ ≤ 12288 := by norm_num
    · calc
        w = 5 * 3 := by simpa only [hr, hs] using! hw
        _ ≤ 12288 := by norm_num

end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
