import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.GuardedSporadicIndexCallbacks
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.GuardedSporadicNormalizerCallbacks
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeExtendedCatalogueSolubleGeneration
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeExtendedCatalogueSufficientSimpleIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Thompson.ThAvoidingClassification

/-! The Th and Monster entries of the two sporadic hypothesis lists follow from the other entries
and TauCeti's classification statement.

`SporadicMonsterFromOthers` runs the endpoint's dispatch with the callback guarded away from the
Monster. Here the guard also excludes the old Thompson index: `ThAvoidingClassification` gives
every finite simple group a catalogue witness whose old index is never `.sporadic .th`, since
TauCeti's Th goes to AxiomMath's native finite model, whose bounds and normalizer prime need no
callback. The result is applied to the old Th model and to the Y555 Monster model. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses
open PrimitiveSocleRawStructure CFSGReduction SolubleSylowNormalizerGeneration
open CFSGAxiomMonsterY443ElevenGenerators

/-- The guard: an old index other than the Monster and Th. -/
abbrev NotMonsterTh (i : CFSG.Index) : Prop := i ≠ .sporadic .monster ∧ i ≠ .sporadic .th

/-- The least-index callback away from the Monster and Th, from the other nineteen non-Mathieu
sporadic groups. -/
theorem index_callback_without_monster_th
    (h : ∀ s ∈ [CFSG.Sporadic.j1, .j2, .j3, .j4, .co1, .co2, .co3, .fi22, .fi23, .fi24Prime,
      .hs, .mcl, .he, .ru, .suz, .onan, .hn, .ly, .babyMonster], IndexBounds s) :
    GuardedIndex.Guarded NotMonsterTh
      RemainingSufficientSimpleIndexAfterMathieuTwentyFourComplete
      ModelBoundsAfterMathieuTwentyFourIndexSquare := by
  intro i hfin hsimple hn hi hq
  cases i
  case sporadic s =>
    cases s
    all_goals first
      | (refine h _ ?_ hn; decide)
      | exact (hq.1 rfl).elim
      | exact (hq.2 rfl).elim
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

/-- The normalizer-pair callback away from the Monster and Th, from the other ten groups of the
list. -/
theorem normalizer_callback_without_monster_th
    (h : ∀ s ∈ [CFSG.Sporadic.co1, .co2, .co3, .he, .hn, .hs, .j3, .j4, .ly, .mcl],
      NormalizerPair s) :
    GuardedNormalizer.Guarded NotMonsterTh RemainingGoodSylowIndexAfterJankoTwoDihedral := by
  intro i hfin hsimple hn hi hq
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
      | exact (hq.1 rfl).elim
      | exact (hq.2 rfl).elim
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

/-- `sufficientSimpleIndexBounds_of_guarded`, with the callback required only away from the
Monster and Th, and the witnesses taken from `ThAvoidingClassification`. -/
theorem sufficientSimpleIndexBounds_of_guarded_th
    (remaining : GuardedIndex.Guarded NotMonsterTh
      RemainingSufficientSimpleIndexAfterMathieuTwentyFourComplete
      ModelBoundsAfterMathieuTwentyFourIndexSquare)
    (hCFSG : TauCeti.ClassificationStatement.{0}) : SufficientSimpleIndexBounds := by
  intro G _ _ _ hn ell hell
  obtain ⟨W, hW⟩ := ThAvoidingClassification.classify hCFSG G hn
  obtain ⟨i, e⟩ := W
  have hth : ThAvoidingClassification.AvoidsTh i := hW
  cases i with
  | inl old =>
    cases old with
    | inl i =>
      let e0 : G ≃* i.val.Model := e
      letI : Finite i.val.Model := Finite.of_equiv G e0.toEquiv
      letI : IsSimpleGroup i.val.Model := e0.symm.isSimpleGroup
      have hnon : ¬IsMulCommutative i.val.Model :=
        fun hc => hn ((isMulCommutative_congr e0).mpr hc)
      exact sufficientSimpleIndexBounds_of_mulEquiv e0
        (GuardedIndex.model_packet (GuardedIndex.retained remaining) i.val hnon
          ⟨i.property, hth i rfl⟩)
        ell hell
    | inr u =>
      let e0 : G ≃* ActualRawMonsterOneFactorOrdinary.Raw.Derived := e
      letI : Finite ActualRawMonsterOneFactorOrdinary.Raw.Derived := Finite.of_equiv G e0.toEquiv
      letI : IsSimpleGroup ActualRawMonsterOneFactorOrdinary.Raw.Derived := e0.symm.isSimpleGroup
      have hnon : ¬IsMulCommutative ActualRawMonsterOneFactorOrdinary.Raw.Derived :=
        fun hc => hn ((isMulCommutative_congr e0).mpr hc)
      exact sufficientSimpleIndexBounds_of_mulEquiv e0
        (ActualRawMonsterSimpleIndex.sufficientSimpleIndexBounds hnon) ell hell
  | inr j =>
    letI : IsSimpleGroup (CFSGNativeGTwoFFourConsumerInstallers.Model j) := e.symm.isSimpleGroup
    exact sufficientSimpleIndexBounds_of_mulEquiv e
      (CFSGNativeGTwoFFourConsumerInstallers.sufficient_index j) ell hell

/-- `simple_normalizerPairs_of_guarded`, with the callback required only away from the Monster
and Th, and the witnesses taken from `ThAvoidingClassification`. -/
theorem simple_normalizerPairs_of_guarded_th
    (hCFSG : TauCeti.ClassificationStatement.{0})
    (remaining : GuardedNormalizer.Guarded NotMonsterTh
      RemainingGoodSylowIndexAfterJankoTwoDihedral)
    (T : Type) [Group T] [Finite T] [IsSimpleGroup T]
    (hn : ¬IsMulCommutative T) : ∃ p, SolubleSylowNormalizerPrime T p := by
  obtain ⟨W, hW⟩ := ThAvoidingClassification.classify hCFSG T hn
  obtain ⟨i, e⟩ := W
  have hth : ThAvoidingClassification.AvoidsTh i := hW
  cases i with
  | inl old =>
    cases old with
    | inl i =>
      let e0 : T ≃* i.val.Model := e
      letI : Finite i.val.Model := Finite.of_equiv T e0.toEquiv
      letI : IsSimpleGroup i.val.Model := e0.symm.isSimpleGroup
      have hnon : ¬IsMulCommutative i.val.Model :=
        fun hc => hn ((isMulCommutative_congr e0).mpr hc)
      obtain ⟨p,hp⟩ := GuardedNormalizer.models
        CFSGAxiomOddOrderBridge.oddOrderSolvability remaining i.val hnon ⟨i.property, hth i rfl⟩
      exact ⟨p,SolubleSylowNormalizerGeneration.map e0.symm hp⟩
    | inr u =>
      let e0 : T ≃* MonsterY443Derived := e
      letI : Finite MonsterY443Derived := Finite.of_equiv T e0.toEquiv
      exact ⟨2,SolubleSylowNormalizerGeneration.map e0.symm
        (of_goodSylowPrime CFSGAxiomOddOrderBridge.rawDerived_goodSylowPrime)⟩
  | inr j =>
    letI : Finite (CFSGNativeGTwoFFourConsumerInstallers.Model j) := Finite.of_equiv T e.toEquiv
    letI : Finite (CFSGCatalogueWithNativeGTwoFFour.Model (Sum.inr j)) := Finite.of_equiv T e.toEquiv
    obtain ⟨p,hp⟩ := CFSGNativeGTwoFFourConsumerInstallers.goodSylow j
    exact ⟨p,SolubleSylowNormalizerGeneration.map e.symm (of_goodSylowPrime hp)⟩

/-- The least-index hypothesis for Th, from the nineteen other non-Mathieu sporadic groups
except the Monster. -/
theorem indexBounds_th (hCFSG : TauCeti.ClassificationStatement.{0})
    (h : ∀ s ∈ [CFSG.Sporadic.j1, .j2, .j3, .j4, .co1, .co2, .co3, .fi22, .fi23, .fi24Prime,
      .hs, .mcl, .he, .ru, .suz, .onan, .hn, .ly, .babyMonster], IndexBounds s) :
    IndexBounds .th := by
  intro _ _ hn ell hell
  exact sufficientSimpleIndexBounds_of_guarded_th (index_callback_without_monster_th h) hCFSG
    _ hn ell hell

/-- The least-index hypothesis for the Monster, from the same nineteen groups. -/
theorem indexBounds_monster_of_th (hCFSG : TauCeti.ClassificationStatement.{0})
    (h : ∀ s ∈ [CFSG.Sporadic.j1, .j2, .j3, .j4, .co1, .co2, .co3, .fi22, .fi23, .fi24Prime,
      .hs, .mcl, .he, .ru, .suz, .onan, .hn, .ly, .babyMonster], IndexBounds s) :
    IndexBounds .monster := by
  intro _ _ hn ell hell
  exact sufficientSimpleIndexBounds_of_guarded_th (index_callback_without_monster_th h) hCFSG
    _ hn ell hell

/-- The normalizer-pair hypothesis for Th, from the ten groups of the list other than Th and the
Monster. -/
theorem normalizerPair_th (hCFSG : TauCeti.ClassificationStatement.{0})
    (h : ∀ s ∈ [CFSG.Sporadic.co1, .co2, .co3, .he, .hn, .hs, .j3, .j4, .ly, .mcl],
      NormalizerPair s) :
    NormalizerPair .th := by
  intro _ _ hn
  exact simple_normalizerPairs_of_guarded_th hCFSG (normalizer_callback_without_monster_th h)
    _ hn

/-- The normalizer-pair hypothesis for the Monster, from the same ten groups. -/
theorem normalizerPair_monster_of_th (hCFSG : TauCeti.ClassificationStatement.{0})
    (h : ∀ s ∈ [CFSG.Sporadic.co1, .co2, .co3, .he, .hn, .hs, .j3, .j4, .ly, .mcl],
      NormalizerPair s) :
    NormalizerPair .monster := by
  intro _ _ hn
  exact simple_normalizerPairs_of_guarded_th hCFSG (normalizer_callback_without_monster_th h)
    _ hn

/-- The full twenty-one-group least-index list, from the nineteen groups other than Th and the
Monster. -/
theorem indexBounds_with_monster_th (hCFSG : TauCeti.ClassificationStatement.{0})
    (h : ∀ s ∈ [CFSG.Sporadic.j1, .j2, .j3, .j4, .co1, .co2, .co3, .fi22, .fi23, .fi24Prime,
      .hs, .mcl, .he, .ru, .suz, .onan, .hn, .ly, .babyMonster], IndexBounds s) :
    ∀ s ∈ [CFSG.Sporadic.j1, .j2, .j3, .j4, .co1, .co2, .co3, .fi22, .fi23, .fi24Prime,
      .hs, .mcl, .he, .ru, .suz, .onan, .hn, .ly, .th, .babyMonster, .monster], IndexBounds s :=
  forall_mem_of_split (A := [.th, .monster]) (by decide)
    (forall_mem_cons_of (indexBounds_th hCFSG h)
      (forall_mem_cons_of (indexBounds_monster_of_th hCFSG h) (forall_mem_nil _))) h

/-- The full twelve-group normalizer-pair list, from the ten groups other than Th and the
Monster. -/
theorem normalizerPairs_with_monster_th (hCFSG : TauCeti.ClassificationStatement.{0})
    (h : ∀ s ∈ [CFSG.Sporadic.co1, .co2, .co3, .he, .hn, .hs, .j3, .j4, .ly, .mcl],
      NormalizerPair s) :
    ∀ s ∈ [CFSG.Sporadic.co1, .co2, .co3, .he, .hn, .hs, .j3, .j4, .ly, .mcl, .th, .monster],
      NormalizerPair s :=
  forall_mem_of_split (A := [.th, .monster]) (by decide)
    (forall_mem_cons_of (normalizerPair_th hCFSG h)
      (forall_mem_cons_of (normalizerPair_monster_of_th hCFSG h) (forall_mem_nil _))) h

end SymmetricSubgroupAsymptotics.SporadicHypotheses
