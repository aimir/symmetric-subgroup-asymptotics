import SymmetricSubgroupAsymptotics.SimpleGroups.ExtendedCatalogueSufficientSimpleIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGSimpleIndexPacketOrTitsSporadic

/-! The least-index callback chain of `ExtendedCatalogueSufficientSimpleIndex.retained_callback`
and `OldNonMonsterPrimitiveOrdinary.model_packet`, restated for a callback that is only required
at indices satisfying a predicate `Q`. Every step of the original chain applies its callback only
at the index it is proving the bound for, so each proof below is the original proof with the
extra hypothesis `Q i` passed along. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction.GuardedIndex
open PrimitiveSocleRawStructure

variable (Q : CFSG.Index → Prop)

/-- A callback with guard `A` and conclusion `B`, required only at indices satisfying `Q`. -/
abbrev Guarded (A B : CFSG.Index → Prop) : Prop :=
  ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
    ¬IsMulCommutative i.Model → A i → Q i → B i

variable {Q}

theorem after_Mathieu24_complete
    (remaining : Guarded Q RemainingSufficientSimpleIndexAfterMathieuTwentyFourComplete
      ModelBoundsAfterMathieuTwentyFourIndexSquare)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model)
    (hi : RemainingSufficientSimpleIndexAfterMathieuTwentyThreeComplete i) (hq : Q i) :
    ModelBoundsAfterMathieuTwentyFourIndexSquare i := by
  by_cases hm : i = .sporadic .m24
  · subst i
    letI : Finite CFSG.Models.Presentations.M24.Model :=
      inferInstanceAs (Finite ((CFSG.Index.sporadic .m24).Model))
    letI : IsSimpleGroup CFSG.Models.Presentations.M24.Model :=
      inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .m24).Model))
    exact CFSGMathieuTwentyFourOuterComplete.sufficient_outer_budget
  · exact remaining i hn ⟨hi,hm⟩ hq

theorem after_Mathieu23_complete
    (remaining : Guarded Q RemainingSufficientSimpleIndexAfterMathieuTwentyThreeComplete
      ModelBoundsAfterMathieuTwentyFourIndexSquare)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model)
    (hi : RemainingSufficientSimpleIndexAfterMathieuTwentyTwoComplete i) (hq : Q i) :
    ModelBoundsAfterMathieuTwentyFourIndexSquare i := by
  by_cases hm : i = .sporadic .m23
  · subst i
    letI : Finite CFSG.Models.Presentations.M23.Model :=
      inferInstanceAs (Finite ((CFSG.Index.sporadic .m23).Model))
    letI : IsSimpleGroup CFSG.Models.Presentations.M23.Model :=
      inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .m23).Model))
    exact CFSGMathieuTwentyThreeOuterComplete.sufficient_outer_budget hn
  · exact remaining i hn ⟨hi,hm⟩ hq

theorem after_Mathieu22_complete
    (remaining : Guarded Q RemainingSufficientSimpleIndexAfterMathieuTwentyTwoComplete
      ModelBoundsAfterMathieuTwentyFourIndexSquare)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model)
    (hi : RemainingSufficientSimpleIndexAfterMathieuTwelveComplete i) (hq : Q i) :
    ModelBoundsAfterMathieuTwentyFourIndexSquare i := by
  by_cases hm : i = .sporadic .m22
  · subst i
    letI : IsSimpleGroup CFSG.Models.Mathieu22 :=
      inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .m22).Model))
    exact CFSGMathieuTwentyTwoOuterComplete.sufficient_outer_budget
  · exact remaining i hn ⟨hi,hm⟩ hq

theorem after_Mathieu12_complete
    (remaining : Guarded Q RemainingSufficientSimpleIndexAfterMathieuTwelveComplete
      ModelBoundsAfterMathieuTwentyFourIndexSquare)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model)
    (hi : RemainingSufficientSimpleIndexAfterMathieuEleven i) (hq : Q i) :
    ModelBoundsAfterMathieuTwentyFourIndexSquare i := by
  by_cases hm : i = .sporadic .m12
  · subst i
    letI : Finite CFSG.Models.Presentations.M12.Model :=
      inferInstanceAs (Finite ((CFSG.Index.sporadic .m12).Model))
    letI : IsSimpleGroup CFSG.Models.Presentations.M12.Model :=
      inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .m12).Model))
    exact CFSGMathieuTwelveOuterBound.sufficient_outer_budget
  · exact remaining i hn ⟨hi,hm⟩ hq

theorem after_Mathieu24_square
    (remaining : Guarded Q RemainingSufficientSimpleIndexAfterMathieuEleven
      ModelBoundsAfterMathieuTwentyFourIndexSquare)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model)
    (hi : RemainingSufficientSimpleIndexAfterMathieuEleven i) (hq : Q i) :
    ModelBoundsAfterMathieuTwentyThreeIndexSquare i :=
  modelBoundsAfterMathieu23Square_of_after_Mathieu24_square i (remaining i hn hi hq)

theorem after_Mathieu23_square
    (remaining : Guarded Q RemainingSufficientSimpleIndexAfterMathieuEleven
      ModelBoundsAfterMathieuTwentyThreeIndexSquare)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model)
    (hi : RemainingSufficientSimpleIndexAfterMathieuEleven i) (hq : Q i) :
    ModelBoundsAfterMathieuTwelveIndexSquare i :=
  modelBoundsAfterMathieu12Square_of_after_Mathieu23_square i hn (remaining i hn hi hq)

theorem after_Mathieu12_square
    (remaining : Guarded Q RemainingSufficientSimpleIndexAfterMathieuEleven
      ModelBoundsAfterMathieuTwelveIndexSquare)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model)
    (hi : RemainingSufficientSimpleIndexAfterMathieuEleven i) (hq : Q i) :
    ModelBoundsAfterMathieuTwentyTwoIndexSquare i :=
  modelBoundsAfterMathieu22Square_of_after_Mathieu12_square i (remaining i hn hi hq)

theorem after_Mathieu11_complete
    (remaining : Guarded Q RemainingSufficientSimpleIndexAfterMathieuEleven
      ModelBoundsAfterMathieuTwentyTwoIndexSquare)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model)
    (hi : RemainingSufficientSimpleIndexAfterTits i) (hq : Q i) :
    ModelBoundsAfterMathieuElevenIndexSquare i := by
  by_cases hm : i = .sporadic .m11
  · subst i
    letI : Finite CFSG.Models.Presentations.M11.Model :=
      inferInstanceAs (Finite ((CFSG.Index.sporadic .m11).Model))
    letI : IsSimpleGroup CFSG.Models.Presentations.M11.Model :=
      inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .m11).Model))
    exact CFSGMathieuElevenOuterBound.sufficient_outer_budget
  · have h := remaining i hn ⟨hi,hm⟩ hq
    clear hq
    cases i <;> try exact h
    next s hfinite hsimple =>
      cases s <;> try exact h
      next => exact (hm rfl).elim

theorem after_Mathieu11_square
    (remaining : Guarded Q RemainingSufficientSimpleIndexAfterTits
      ModelBoundsAfterMathieuElevenIndexSquare)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model)
    (hi : RemainingSufficientSimpleIndexAfterTits i) (hq : Q i) :
    ModelBoundsAfterMathieuTwentyTwoIndexSquare i :=
  modelBoundsAfterMathieu22Square_of_after_Mathieu11_square i (remaining i hn hi hq)

theorem after_Mathieu22_square
    (remaining : Guarded Q RemainingSufficientSimpleIndexAfterTits
      ModelBoundsAfterMathieuTwentyTwoIndexSquare)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model)
    (hi : RemainingSufficientSimpleIndexAfterTits i) (hq : Q i) :
    ModelBoundsAfterTitsIndexSquare i :=
  modelBoundsAfterTitsSquare_of_after_Mathieu22_square i (remaining i hn hi hq)

theorem after_Tits
    (remaining : Guarded Q RemainingSufficientSimpleIndexAfterTits
      ModelBoundsAfterTitsIndexSquare)
    (i : CFSG.Index) [Finite i.Model] [hsimple : IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model)
    (hi : RemainingSufficientSimpleIndexAfterReeFFourOuter i) (hq : Q i) :
    ModelBoundsAfterTitsIndexSquare i := by
  by_cases ht : i = .tits
  · subst i
    letI : IsSimpleGroup CFSG.Models.Tits := hsimple
    exact CFSGTitsCompleteOuterBudget.tits_sufficient_outer_budget
  · exact remaining i hn ⟨hi,ht⟩ hq

/-- The guarded form of `ExtendedCatalogueSufficientSimpleIndex.retained_callback`. -/
theorem retained
    (remaining : Guarded Q RemainingSufficientSimpleIndexAfterMathieuTwentyFourComplete
      ModelBoundsAfterMathieuTwentyFourIndexSquare) :
    Guarded Q RemainingSufficientSimpleIndexAfterReeFFourOuter
      ModelBoundsAfterReeFFourIndexSquare := by
  intro i _ _ hn hi hq
  have h24 := after_Mathieu24_complete remaining
  have h23 := after_Mathieu23_complete h24
  have h22 := after_Mathieu22_complete h23
  have h12 := after_Mathieu12_complete h22
  have h24square := after_Mathieu24_square h12
  have h23square := after_Mathieu23_square h24square
  have h12square := after_Mathieu12_square h23square
  have h11 := after_Mathieu11_complete h12square
  have h11square := after_Mathieu11_square h11
  have h22square := after_Mathieu22_square h11square
  exact modelBoundsAfterReeFFourSquare_of_after_Tits_square i hn
    (after_Tits h22square i hn hi hq)

/-- The guarded form of `OldNonMonsterPrimitiveOrdinary.model_packet`. -/
theorem model_packet
    (remaining : Guarded Q RemainingSufficientSimpleIndexAfterReeFFourOuter
      ModelBoundsAfterReeFFourIndexSquare)
    (j : CFSG.Index) [Finite j.Model] [IsSimpleGroup j.Model]
    (hn : ¬IsMulCommutative j.Model) (hq : Q j) : ModelSufficientSimpleIndexBounds j := by
  rcases CFSGSimpleIndexPacketOrTitsSporadic.model_packet_or_remaining j hn with hp | hj
  · exact hp
  · cases j <;> try { exact False.elim hj }
    case tits => exact remaining .tits hn (by trivial) hq
    case sporadic s hfinite hsimple => exact remaining (.sporadic s) hn (by trivial) hq

/-- The least-index callback, required only away from the Monster, follows from `IndexBounds`
for the twenty sporadic groups other than the Mathieu groups and the Monster. -/
theorem callback_without_monster
    (h : ∀ s ∈ [CFSG.Sporadic.j1, .j2, .j3, .j4, .co1, .co2, .co3, .fi22, .fi23, .fi24Prime,
      .hs, .mcl, .he, .ru, .suz, .onan, .hn, .ly, .th, .babyMonster],
      SporadicHypotheses.IndexBounds s) :
    Guarded (fun i => i ≠ .sporadic .monster)
      RemainingSufficientSimpleIndexAfterMathieuTwentyFourComplete
      ModelBoundsAfterMathieuTwentyFourIndexSquare := by
  intro i hfin hsimple hn hi hq
  cases i
  case sporadic s =>
    cases s
    all_goals first
      | (refine h _ ?_ hn; decide)
      | exact (hq rfl).elim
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

end SymmetricSubgroupAsymptotics.CFSGReduction.GuardedIndex
