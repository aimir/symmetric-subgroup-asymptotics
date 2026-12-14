import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.GuardedSporadicIndexCallbacks
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.GuardedSporadicNormalizerCallbacks
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeExtendedCatalogueSufficientSimpleIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeExtendedCatalogueSolubleGeneration

/-! The Monster entries of the two sporadic hypothesis lists follow from the other entries and
the classification.

The endpoint sends every finite simple group through the catalogue classification
`CFSGCatalogueWithNativeGTwoFFour.Classification`. Its old-index branch excludes the
Y555 Monster by type, its Monster branch is AxiomMath's Y443 group, and the native branch
carries its own bounds. So the endpoint's dispatch
(`NativeExtendedCatalogueSufficientSimpleIndex.sufficientSimpleIndexBounds` and
`NativeExtendedCatalogueSolubleGeneration.simple_normalizerPairs`) only ever applies the sporadic
callbacks away from the Monster. Below, the same dispatch is run with the guarded callback
chains, and the result is applied to the Y555 model itself. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses
open PrimitiveSocleRawStructure CFSGReduction SolubleSylowNormalizerGeneration
open CFSGAxiomMonsterY443ElevenGenerators

/-- `NativeExtendedCatalogueSufficientSimpleIndex.sufficientSimpleIndexBounds`, with the callback
required only away from the Monster. -/
theorem sufficientSimpleIndexBounds_of_guarded
    (remaining : GuardedIndex.Guarded (fun i => i ≠ .sporadic .monster)
      RemainingSufficientSimpleIndexAfterMathieuTwentyFourComplete
      ModelBoundsAfterMathieuTwentyFourIndexSquare)
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) : SufficientSimpleIndexBounds := by
  intro G _ _ _ hn ell hell
  obtain ⟨i,e⟩ := CFSGCatalogueWithNativeGTwoFFour.modelWitness hclass G hn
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
        (GuardedIndex.model_packet (GuardedIndex.retained remaining) i.val hnon i.property)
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

/-- `NativeExtendedCatalogueSolubleGeneration.simple_normalizerPairs`, with the callback required
only away from the Monster. -/
theorem simple_normalizerPairs_of_guarded
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification)
    (remaining : GuardedNormalizer.Guarded (fun i => i ≠ .sporadic .monster)
      RemainingGoodSylowIndexAfterJankoTwoDihedral)
    (T : Type) [Group T] [Finite T] [IsSimpleGroup T]
    (hn : ¬IsMulCommutative T) : ∃ p, SolubleSylowNormalizerPrime T p := by
  obtain ⟨i,e⟩ := CFSGCatalogueWithNativeGTwoFFour.modelWitness hclass T hn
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
        CFSGAxiomOddOrderBridge.oddOrderSolvability remaining i.val hnon i.property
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

/-- The least-index hypothesis for the Monster follows from those for the twenty other
non-Mathieu sporadic groups and the classification. -/
theorem indexBounds_monster (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification)
    (h : ∀ s ∈ [CFSG.Sporadic.j1, .j2, .j3, .j4, .co1, .co2, .co3, .fi22, .fi23, .fi24Prime,
      .hs, .mcl, .he, .ru, .suz, .onan, .hn, .ly, .th, .babyMonster], IndexBounds s) :
    IndexBounds .monster := by
  intro _ _ hn ell hell
  exact sufficientSimpleIndexBounds_of_guarded (GuardedIndex.callback_without_monster h) hclass
    _ hn ell hell

/-- The normalizer-pair hypothesis for the Monster follows from those for the eleven other
sporadic groups of the list and the classification. -/
theorem normalizerPair_monster (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification)
    (h : ∀ s ∈ [CFSG.Sporadic.co1, .co2, .co3, .he, .hn, .hs, .j3, .j4, .ly, .mcl, .th],
      NormalizerPair s) :
    NormalizerPair .monster := by
  intro _ _ hn
  exact simple_normalizerPairs_of_guarded hclass (GuardedNormalizer.callback_without_monster h)
    _ hn

/-- The full twenty-one-group least-index list, from the twenty groups other than the Monster. -/
theorem indexBounds_with_monster (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification)
    (h : ∀ s ∈ [CFSG.Sporadic.j1, .j2, .j3, .j4, .co1, .co2, .co3, .fi22, .fi23, .fi24Prime,
      .hs, .mcl, .he, .ru, .suz, .onan, .hn, .ly, .th, .babyMonster], IndexBounds s) :
    ∀ s ∈ [CFSG.Sporadic.j1, .j2, .j3, .j4, .co1, .co2, .co3, .fi22, .fi23, .fi24Prime,
      .hs, .mcl, .he, .ru, .suz, .onan, .hn, .ly, .th, .babyMonster, .monster], IndexBounds s :=
  forall_mem_of_split (A := [.monster]) (by decide)
    (forall_mem_cons_of (indexBounds_monster hclass h) (forall_mem_nil _)) h

/-- The full twelve-group normalizer-pair list, from the eleven groups other than the Monster. -/
theorem normalizerPairs_with_monster (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification)
    (h : ∀ s ∈ [CFSG.Sporadic.co1, .co2, .co3, .he, .hn, .hs, .j3, .j4, .ly, .mcl, .th],
      NormalizerPair s) :
    ∀ s ∈ [CFSG.Sporadic.co1, .co2, .co3, .he, .hn, .hs, .j3, .j4, .ly, .mcl, .th, .monster],
      NormalizerPair s :=
  forall_mem_of_split (A := [.monster]) (by decide)
    (forall_mem_cons_of (normalizerPair_monster hclass h) (forall_mem_nil _)) h

end SymmetricSubgroupAsymptotics.SporadicHypotheses
