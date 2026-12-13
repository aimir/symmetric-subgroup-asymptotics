import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoTwoDihedralT1Reduction
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGSevenTargetsMathieuTwentyFourComplete
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGSevenTargetsMathieuTwentyFourIndexSquare
import SymmetricSubgroupAsymptotics.SimpleGroups.SolubleSylowNormalizerPrime

/-! The two sporadic-group hypotheses of the Erdős 1162 corollary, one sporadic group at a time.

`NormalizerPair s` is the normalizer-pair hypothesis for the sporadic group `s`, and
`IndexBounds s` is the least-index and outer-order hypothesis. The two adapters below show
that the original callbacks, stated through chains of `Remaining…` predicates, follow from
these properties for exactly the twelve and twenty-one sporadic groups the chains leave. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses
open CFSGReduction

/-- The normalizer-pair hypothesis for one sporadic group: if its model is finite, simple and
not commutative, some prime has a soluble Sylow normalizer that generates the model together
with one conjugate. -/
abbrev NormalizerPair (s : CFSG.Sporadic) : Prop :=
  ∀ [Finite (CFSG.Index.sporadic s).Model] [IsSimpleGroup (CFSG.Index.sporadic s).Model],
    ¬IsMulCommutative (CFSG.Index.sporadic s).Model →
      ∃ p, SolubleSylowNormalizerGeneration.SolubleSylowNormalizerPrime
        (CFSG.Index.sporadic s).Model p

/-- The least-index and outer-order hypothesis for one sporadic group: if its model is
finite, simple and not commutative, its least proper index `ℓ` satisfies `ℓ² < |S|` and the
outer-order budget at `ℓ`. -/
abbrev IndexBounds (s : CFSG.Sporadic) : Prop :=
  ∀ [Finite (CFSG.Index.sporadic s).Model] [IsSimpleGroup (CFSG.Index.sporadic s).Model],
    ¬IsMulCommutative (CFSG.Index.sporadic s).Model →
      ModelSufficientSimpleIndexBounds (CFSG.Index.sporadic s)

/-- A property of sporadic groups holds on every element of `a :: L` if it holds at `a` and on
`L`. -/
theorem forall_mem_cons_of {P : CFSG.Sporadic → Prop} {a : CFSG.Sporadic} {L : List CFSG.Sporadic}
    (ha : P a) (hL : ∀ s ∈ L, P s) : ∀ s ∈ a :: L, P s := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact ha
  · exact hL s hs

theorem forall_mem_nil (P : CFSG.Sporadic → Prop) : ∀ s ∈ ([] : List CFSG.Sporadic), P s := by
  intro s hs
  cases hs

/-- Shortening a list: if every group in `L` lies in `A` or in `L'`, a property proved on `A`
and assumed on `L'` holds on `L`. -/
theorem forall_mem_of_split {P : CFSG.Sporadic → Prop} {L A L' : List CFSG.Sporadic}
    (hsplit : ∀ s ∈ L, s ∈ A ∨ s ∈ L') (hA : ∀ s ∈ A, P s) (hL' : ∀ s ∈ L', P s) :
    ∀ s ∈ L, P s :=
  fun s hs => (hsplit s hs).elim (hA s) (hL' s)

/-- The original normalizer callback follows from `NormalizerPair` for the twelve sporadic
groups that its guard leaves. -/
theorem normalizer_callback_of_twelve
    (h : ∀ s ∈ [CFSG.Sporadic.co1, .co2, .co3, .he, .hn, .hs, .j3, .j4, .ly, .mcl, .th,
      .monster], NormalizerPair s) :
    ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingGoodSylowIndexAfterJankoTwoDihedral i →
        ∃ p, SolubleSylowNormalizerGeneration.SolubleSylowNormalizerPrime i.Model p := by
  intro i hfin hsimple hn hi
  cases i
  case cyclic p hp =>
    exfalso
    apply hn
    change IsMulCommutative (Multiplicative (ZMod p))
    infer_instance
  case sporadic s =>
    cases s
    all_goals first
      | (refine h _ ?_ hn; decide)
      | (exfalso
         simp [RemainingGoodSylowIndexAfterJankoTwoDihedral,
          RemainingGoodSylowIndexAfterSuzBray, RemainingGoodSylowIndexAfterBinaryFrames,
          RemainingGoodSylowIndexAfterONBinary, RemainingGoodSylowIndexAfterRuBinary,
          RemainingGoodSylowIndexAfterMathieuTwentyFour,
          RemainingGoodSylowIndexAfterMathieuTwentyThree,
          RemainingGoodSylowIndexAfterMathieuTwelve, RemainingGoodSylowIndexAfterMathieuEleven,
          RemainingGoodSylowIndexAfterMathieuTwentyTwo, RemainingGoodSylowIndexAfterTits,
          RemainingGoodSylowIndexAfterReeFFour] at hi)
  all_goals
    exfalso
    simp [RemainingGoodSylowIndexAfterJankoTwoDihedral,
      RemainingGoodSylowIndexAfterSuzBray, RemainingGoodSylowIndexAfterBinaryFrames,
      RemainingGoodSylowIndexAfterONBinary, RemainingGoodSylowIndexAfterRuBinary,
      RemainingGoodSylowIndexAfterMathieuTwentyFour,
      RemainingGoodSylowIndexAfterMathieuTwentyThree,
      RemainingGoodSylowIndexAfterMathieuTwelve, RemainingGoodSylowIndexAfterMathieuEleven,
      RemainingGoodSylowIndexAfterMathieuTwentyTwo, RemainingGoodSylowIndexAfterTits,
      RemainingGoodSylowIndexAfterReeFFour, RemainingGoodSylowIndexAfterReeGTwo,
      RemainingGoodSylowIndexAfterTwistedE6, RemainingGoodSylowIndexAfterFFour,
      RemainingGoodSylowIndexAfterTriality, RemainingGoodSylowIndexAfterTwistedD,
      RemainingGoodSylowIndexAfterUnitary,
      RemainingGoodSylowIndexWithoutClassicalSuzukiEAlternatingTwistedA2AndG2,
      RemainingGoodSylowIndexWithoutClassicalSuzukiEAlternatingAndTwistedA2,
      RemainingGoodSylowIndexWithoutClassicalSuzukiEAndA5AndTwistedA2,
      RemainingGoodSylowIndexWithoutClassicalSuzukiEAndA5,
      RemainingGoodSylowIndexWithoutClassicalSuzukiE,
      RemainingGoodSylowIndexWithoutTypeASuzukiBCD, RemainingGoodSylowIndexWithoutTypeASuzukiBC,
      RemainingGoodSylowIndexWithoutTypeASuzukiCCharTwoB,
      RemainingGoodSylowIndexWithoutTypeASuzukiC,
      RemainingGoodSylowIndexWithoutTypeASuzuki] at hi
  all_goals exact hi _ ‹_› rfl

/-- The original least-index callback follows from `IndexBounds` for the twenty-one sporadic
groups other than the Mathieu groups. The conclusion is the body of
`NativeExtendedCatalogueLMMNumericalCallback`. -/
theorem simpleIndex_callback_of_twentyOne
    (h : ∀ s ∈ [CFSG.Sporadic.j1, .j2, .j3, .j4, .co1, .co2, .co3, .fi22, .fi23, .fi24Prime,
      .hs, .mcl, .he, .ru, .suz, .onan, .hn, .ly, .th, .babyMonster, .monster],
      IndexBounds s) :
    ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingSufficientSimpleIndexAfterMathieuTwentyFourComplete i →
        ModelBoundsAfterMathieuTwentyFourIndexSquare i := by
  intro i hfin hsimple hn hi
  cases i
  case sporadic s =>
    cases s
    all_goals first
      | (refine h _ ?_ hn; decide)
      | (exfalso
         simp [RemainingSufficientSimpleIndexAfterMathieuTwentyFourComplete,
          RemainingSufficientSimpleIndexAfterMathieuTwentyThreeComplete,
          RemainingSufficientSimpleIndexAfterMathieuTwentyTwoComplete,
          RemainingSufficientSimpleIndexAfterMathieuTwelveComplete,
          RemainingSufficientSimpleIndexAfterMathieuEleven] at hi)
  all_goals
    exfalso
    simp [RemainingSufficientSimpleIndexAfterMathieuTwentyFourComplete,
      RemainingSufficientSimpleIndexAfterMathieuTwentyThreeComplete,
      RemainingSufficientSimpleIndexAfterMathieuTwentyTwoComplete,
      RemainingSufficientSimpleIndexAfterMathieuTwelveComplete,
      RemainingSufficientSimpleIndexAfterMathieuEleven, RemainingSufficientSimpleIndexAfterTits,
      RemainingSufficientSimpleIndexAfterReeFFourOuter,
      RemainingSufficientSimpleIndexAfterReeGTwoOuter, RemainingSufficientSimpleIndexAfterGTwoOuter,
      RemainingSufficientSimpleIndexAfterFFourOuter,
      RemainingSufficientSimpleIndexAfterTrialityOuter,
      RemainingSufficientSimpleIndexAfterTwistedE6Outer,
      RemainingSufficientSimpleIndexAfterUnitaryOuter,
      RemainingSufficientSimpleIndexAfterTwistedDOuter,
      RemainingSufficientSimpleIndexAfterUnitaryRankTwo,
      RemainingSufficientSimpleIndexAfterExceptionalE,
      RemainingSufficientSimpleIndexModelWithoutClassicalSuzuki,
      RemainingSimpleIndexModelWithoutTypeASuzukiCBDHigh, RemainingSimpleIndexModelWithoutTypeASuzukiCB,
      RemainingSimpleIndexModelWithoutTypeASuzukiC, RemainingSimpleIndexModelWithoutTypeASuzuki,
      RemainingSimpleIndexModelWithoutSuzukiPSLTwo, RemainingSimpleIndexModelWithoutSuzuki,
      RemainingSimpleIndexModel] at hi

end SymmetricSubgroupAsymptotics.SporadicHypotheses
