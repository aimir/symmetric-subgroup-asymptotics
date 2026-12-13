import SymmetricSubgroupAsymptotics.SimpleGroups.ExtendedCatalogueClosedNormalizerModels
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists

/-! The normalizer-pair callback chain of `ExtendedCatalogueClosedNormalizerModels.models_of_remaining`,
restated for a callback that is only required at indices satisfying a predicate `Q`. Every step
of the original chain applies its callback only at the index it is proving the property for, so
each proof below is the original proof with the extra hypothesis `Q i` passed along. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SolubleSylowNormalizerGeneration.GuardedNormalizer
open CFSGReduction
open SylowTwoNormalizerOfOddOrderSolvability (OddOrderSolvability)

variable (Q : CFSG.Index → Prop)

/-- A normalizer-pair callback with guard `A`, required only at indices satisfying `Q`. -/
abbrev Guarded (A : CFSG.Index → Prop) : Prop :=
  ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
    ¬IsMulCommutative i.Model → A i → Q i → ∃ p, SolubleSylowNormalizerPrime i.Model p

variable {Q}

theorem after_janko_two_dihedral (hodd : OddOrderSolvability)
    (remaining : Guarded Q RemainingGoodSylowIndexAfterJankoTwoDihedral)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingGoodSylowIndexAfterSuzBray i) (hq : Q i) :
    ∃ p, SolubleSylowNormalizerPrime i.Model p := by
  by_cases hj : i = .sporadic .j2
  · subst i
    letI : Finite CFSG.Models.Presentations.J2.Model :=
      inferInstanceAs (Finite ((CFSG.Index.sporadic .j2).Model))
    letI : IsSimpleGroup CFSG.Models.Presentations.J2.Model :=
      inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .j2).Model))
    exact ⟨2, of_goodSylowPrime (OddOrderSolvabilityClosedBinaryModels.JankoTwo.goodSylowPrime hodd)⟩
  · exact remaining i hn ⟨hi,hj⟩ hq

theorem after_suz_bray (hodd : OddOrderSolvability)
    (remaining : Guarded Q RemainingGoodSylowIndexAfterSuzBray)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingGoodSylowIndexAfterBinaryFrames i)
    (hq : Q i) :
    ∃ p, SolubleSylowNormalizerPrime i.Model p := by
  by_cases hs : i = .sporadic .suz
  · subst i
    letI : Finite CFSG.Models.MatrixGroups.Suz.Model :=
      inferInstanceAs (Finite ((CFSG.Index.sporadic .suz).Model))
    exact ⟨2, of_goodSylowPrime (OddOrderSolvabilityClosedBinaryModels.Suz.goodSylowPrime hodd hn)⟩
  · exact remaining i hn ⟨hi,hs⟩ hq

theorem after_binary_frames (hodd : OddOrderSolvability)
    (remaining : Guarded Q RemainingGoodSylowIndexAfterBinaryFrames)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingGoodSylowIndexAfterONBinary i) (hq : Q i) :
    ∃ p, SolubleSylowNormalizerPrime i.Model p := by
  by_cases hm : i = .sporadic .j1
  · subst i
    letI : Finite CFSG.Models.Presentations.J1.Model :=
      inferInstanceAs (Finite ((CFSG.Index.sporadic .j1).Model))
    letI : IsSimpleGroup CFSG.Models.Presentations.J1.Model :=
      inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .j1).Model))
    exact ⟨2, of_goodSylowPrime (OddOrderSolvabilityClosedBinaryModels.JankoOne.goodSylowPrime hodd)⟩
  · by_cases hf22 : i = .sporadic .fi22
    · subst i
      letI : Finite (CFSG.Models.YGroups.SimpleSection CFSG.Models.YGroups.arms332) :=
        inferInstanceAs (Finite ((CFSG.Index.sporadic .fi22).Model))
      exact ⟨2, of_goodSylowPrime (OddOrderSolvabilityClosedBinaryModels.Y.goodSylowPrime CFSG.Models.YGroups.arms332 hodd)⟩
    · by_cases hf23 : i = .sporadic .fi23
      · subst i
        letI : Finite (CFSG.Models.YGroups.SimpleSection CFSG.Models.YGroups.arms432) :=
          inferInstanceAs (Finite ((CFSG.Index.sporadic .fi23).Model))
        exact ⟨2, of_goodSylowPrime (OddOrderSolvabilityClosedBinaryModels.Y.goodSylowPrime CFSG.Models.YGroups.arms432 hodd)⟩
      · by_cases hf24 : i = .sporadic .fi24Prime
        · subst i
          letI : Finite (CFSG.Models.YGroups.SimpleSection CFSG.Models.YGroups.arms442) :=
            inferInstanceAs (Finite ((CFSG.Index.sporadic .fi24Prime).Model))
          exact ⟨2, of_goodSylowPrime (OddOrderSolvabilityClosedBinaryModels.Y.goodSylowPrime CFSG.Models.YGroups.arms442 hodd)⟩
        · by_cases hb : i = .sporadic .babyMonster
          · subst i
            letI : Finite (CFSG.Models.YGroups.SimpleSection CFSG.Models.YGroups.arms433) :=
              inferInstanceAs (Finite ((CFSG.Index.sporadic .babyMonster).Model))
            exact ⟨2, of_goodSylowPrime (OddOrderSolvabilityClosedBinaryModels.Y.goodSylowPrime CFSG.Models.YGroups.arms433 hodd)⟩
          · exact remaining i hn ⟨hi, hm, hf22, hf23, hf24, hb⟩ hq

theorem after_ON_binary (hodd : OddOrderSolvability)
    (remaining : Guarded Q RemainingGoodSylowIndexAfterONBinary)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingGoodSylowIndexAfterRuBinary i) (hq : Q i) :
    ∃ p, SolubleSylowNormalizerPrime i.Model p := by
  by_cases hm : i = .sporadic .onan
  · subst i
    letI : Finite CFSG.Models.MatrixGroups.ON.Model :=
      inferInstanceAs (Finite ((CFSG.Index.sporadic .onan).Model))
    letI : IsSimpleGroup CFSG.Models.MatrixGroups.ON.Model :=
      inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .onan).Model))
    exact ⟨2, of_goodSylowPrime (OddOrderSolvabilityClosedBinaryModels.ON.goodSylowPrime hodd hn)⟩
  · exact remaining i hn ⟨hi,hm⟩ hq

theorem after_Ru_binary (hodd : OddOrderSolvability)
    (remaining : Guarded Q RemainingGoodSylowIndexAfterRuBinary)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingGoodSylowIndexAfterMathieuTwentyFour i)
    (hq : Q i) :
    ∃ p, SolubleSylowNormalizerPrime i.Model p := by
  by_cases hm : i = .sporadic .ru
  · subst i
    letI : Finite CFSG.Models.MatrixGroups.Ru.Model :=
      inferInstanceAs (Finite ((CFSG.Index.sporadic .ru).Model))
    letI : IsSimpleGroup CFSG.Models.MatrixGroups.Ru.Model :=
      inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .ru).Model))
    exact ⟨2, of_goodSylowPrime (OddOrderSolvabilityClosedBinaryModels.Ru.goodSylowPrime hodd hn)⟩
  · exact remaining i hn ⟨hi,hm⟩ hq

theorem after_Mathieu24 (remaining : Guarded Q RemainingGoodSylowIndexAfterMathieuTwentyFour)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingGoodSylowIndexAfterMathieuTwentyThree i)
    (hq : Q i) :
    ∃ p, SolubleSylowNormalizerPrime i.Model p := by
  by_cases hm : i = .sporadic .m24
  · subst i
    letI : Finite CFSG.Models.Presentations.M24.Model :=
      inferInstanceAs (Finite ((CFSG.Index.sporadic .m24).Model))
    letI : IsSimpleGroup CFSG.Models.Presentations.M24.Model :=
      inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .m24).Model))
    exact ⟨23, of_goodSylowPrime (CFSGMathieuTwentyFourGoodSylowTwentyThree.goodSylowPrime)⟩
  · exact remaining i hn ⟨hi, hm⟩ hq

theorem after_Mathieu23 (remaining : Guarded Q RemainingGoodSylowIndexAfterMathieuTwentyThree)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingGoodSylowIndexAfterMathieuTwelve i)
    (hq : Q i) :
    ∃ p, SolubleSylowNormalizerPrime i.Model p := by
  by_cases hm : i = .sporadic .m23
  · subst i
    letI : Finite CFSG.Models.Presentations.M23.Model :=
      inferInstanceAs (Finite ((CFSG.Index.sporadic .m23).Model))
    letI : IsSimpleGroup CFSG.Models.Presentations.M23.Model :=
      inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .m23).Model))
    exact ⟨23, of_goodSylowPrime (CFSGMathieuTwentyThreeGoodSylowTwentyThree.goodSylowPrime)⟩
  · exact remaining i hn ⟨hi, hm⟩ hq

theorem after_Mathieu12 (remaining : Guarded Q RemainingGoodSylowIndexAfterMathieuTwelve)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingGoodSylowIndexAfterMathieuEleven i)
    (hq : Q i) :
    ∃ p, SolubleSylowNormalizerPrime i.Model p := by
  by_cases hm : i = .sporadic .m12
  · subst i
    letI : Finite CFSG.Models.Presentations.M12.Model :=
      inferInstanceAs (Finite ((CFSG.Index.sporadic .m12).Model))
    letI : IsSimpleGroup CFSG.Models.Presentations.M12.Model :=
      inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .m12).Model))
    exact ⟨11, of_goodSylowPrime (CFSGMathieuTwelveGoodSylowEleven.goodSylowPrime)⟩
  · exact remaining i hn ⟨hi, hm⟩ hq

theorem after_Mathieu11 (remaining : Guarded Q RemainingGoodSylowIndexAfterMathieuEleven)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingGoodSylowIndexAfterMathieuTwentyTwo i)
    (hq : Q i) :
    ∃ p, SolubleSylowNormalizerPrime i.Model p := by
  by_cases hm : i=.sporadic .m11
  · subst i
    letI : Finite CFSG.Models.Presentations.M11.Model :=
      inferInstanceAs (Finite ((CFSG.Index.sporadic .m11).Model))
    letI : IsSimpleGroup CFSG.Models.Presentations.M11.Model :=
      inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .m11).Model))
    exact ⟨2, of_goodSylowPrime (CFSGMathieuElevenGoodSylowTwo.goodSylowPrime)⟩
  · exact remaining i hn ⟨hi,hm⟩ hq

theorem after_Mathieu22 (remaining : Guarded Q RemainingGoodSylowIndexAfterMathieuTwentyTwo)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingGoodSylowIndexAfterTits i) (hq : Q i) :
    ∃ p, SolubleSylowNormalizerPrime i.Model p := by
  by_cases hm : i=.sporadic .m22
  · subst i
    exact ⟨11, of_goodSylowPrime (CFSGMathieuTwentyTwoGoodSylowEleven.goodSylowPrime)⟩
  · exact remaining i hn ⟨hi,hm⟩ hq

theorem after_Tits (remaining : Guarded Q RemainingGoodSylowIndexAfterTits)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingGoodSylowIndexAfterReeFFour i) (hq : Q i) :
    ∃ p, SolubleSylowNormalizerPrime i.Model p := by
  by_cases ht : i = .tits
  · subst i
    exact ⟨2, of_goodSylowPrime (tits_goodSylowPrime)⟩
  · exact remaining i hn ⟨hi, ht⟩ hq

theorem after_ReeFFour (remaining : Guarded Q RemainingGoodSylowIndexAfterReeFFour)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingGoodSylowIndexAfterReeGTwo i) (hq : Q i) :
    ∃ p, SolubleSylowNormalizerPrime i.Model p := by
  by_cases hree : ∃ (m : ℕ) (hm : 1 ≤ m), i = .reeF4 m hm
  · obtain ⟨m,hm,rfl⟩ := hree
    exact ⟨2, of_goodSylowPrime (CFSGReeFFourOriginalGoodSylow.original_goodSylowPrime m (by omega))⟩
  · apply remaining i hn _ hq
    exact ⟨hi,fun m hm he => hree ⟨m,hm,he⟩⟩

/-- The guarded form of `ExtendedCatalogueClosedNormalizerModels.models_of_remaining`. -/
theorem models (hodd : OddOrderSolvability)
    (remaining : Guarded Q RemainingGoodSylowIndexAfterJankoTwoDihedral)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hq : Q i) : ∃ p, SolubleSylowNormalizerPrime i.Model p := by
  rcases model_goodSylow_or_remaining_after_ReeGTwo i hn with h | hi
  · obtain ⟨p, hp⟩ := h
    exact ⟨p, of_goodSylowPrime hp⟩
  · exact (after_ReeFFour (after_Tits (after_Mathieu22 (after_Mathieu11 (after_Mathieu12
      (after_Mathieu23 (after_Mathieu24 (after_Ru_binary hodd (after_ON_binary hodd
      (after_binary_frames hodd (after_suz_bray hodd
      (after_janko_two_dihedral hodd remaining)))))))))))) i hn hi hq

/-- The normalizer-pair callback, required only away from the Monster, follows from
`NormalizerPair` for the eleven other sporadic groups that its guard leaves. -/
theorem callback_without_monster
    (h : ∀ s ∈ [CFSG.Sporadic.co1, .co2, .co3, .he, .hn, .hs, .j3, .j4, .ly, .mcl, .th],
      SporadicHypotheses.NormalizerPair s) :
    Guarded (fun i => i ≠ .sporadic .monster) RemainingGoodSylowIndexAfterJankoTwoDihedral := by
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
      | exact (hq rfl).elim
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

end SymmetricSubgroupAsymptotics.SolubleSylowNormalizerGeneration.GuardedNormalizer
