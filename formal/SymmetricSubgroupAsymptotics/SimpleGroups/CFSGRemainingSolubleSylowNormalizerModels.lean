import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoTwoDihedralT1Reduction
import SymmetricSubgroupAsymptotics.SimpleGroups.SolubleSylowNormalizerSuzuki

/-! The exact twelve remaining tags retain their old guard. Every closed
GoodSylow branch coerces to the weaker normalizer-pair property. This file
does not yet delete an unchecked native J3/McL/HS branch. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SolubleSylowNormalizerGeneration
open CFSGReduction

theorem normalizer_callback_after_ReeFFour
    (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingGoodSylowIndexAfterReeFFour i →
        ∃ p, SolubleSylowNormalizerPrime i.Model p)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingGoodSylowIndexAfterReeGTwo i) :
    ∃ p, SolubleSylowNormalizerPrime i.Model p := by
  by_cases hree : ∃ (m : ℕ) (hm : 1 ≤ m), i = .reeF4 m hm
  · obtain ⟨m,hm,rfl⟩ := hree
    exact ⟨2, of_goodSylowPrime (CFSGReeFFourOriginalGoodSylow.original_goodSylowPrime m (by omega))⟩
  · apply remaining i hn
    exact ⟨hi,fun m hm he => hree ⟨m,hm,he⟩⟩

theorem normalizer_callback_after_Tits
    (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingGoodSylowIndexAfterTits i →
        ∃ p, SolubleSylowNormalizerPrime i.Model p)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingGoodSylowIndexAfterReeFFour i) :
    ∃ p, SolubleSylowNormalizerPrime i.Model p := by
  by_cases ht : i = .tits
  · subst i
    exact ⟨2, of_goodSylowPrime (tits_goodSylowPrime)⟩
  · exact remaining i hn ⟨hi, ht⟩

theorem normalizer_callback_after_Mathieu22
    (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingGoodSylowIndexAfterMathieuTwentyTwo i →
        ∃ p, SolubleSylowNormalizerPrime i.Model p)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingGoodSylowIndexAfterTits i) :
    ∃ p, SolubleSylowNormalizerPrime i.Model p := by
  by_cases hm : i=.sporadic .m22
  · subst i
    exact ⟨11, of_goodSylowPrime (CFSGMathieuTwentyTwoGoodSylowEleven.goodSylowPrime)⟩
  · exact remaining i hn ⟨hi,hm⟩

theorem normalizer_callback_after_Mathieu11
    (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingGoodSylowIndexAfterMathieuEleven i →
        ∃ p, SolubleSylowNormalizerPrime i.Model p)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingGoodSylowIndexAfterMathieuTwentyTwo i) :
    ∃ p, SolubleSylowNormalizerPrime i.Model p := by
  by_cases hm : i=.sporadic .m11
  · subst i
    letI : Finite CFSG.Models.Presentations.M11.Model :=
      inferInstanceAs (Finite ((CFSG.Index.sporadic .m11).Model))
    letI : IsSimpleGroup CFSG.Models.Presentations.M11.Model :=
      inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .m11).Model))
    exact ⟨2, of_goodSylowPrime (CFSGMathieuElevenGoodSylowTwo.goodSylowPrime)⟩
  · exact remaining i hn ⟨hi,hm⟩

theorem normalizer_callback_after_Mathieu12
    (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingGoodSylowIndexAfterMathieuTwelve i →
        ∃ p, SolubleSylowNormalizerPrime i.Model p)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingGoodSylowIndexAfterMathieuEleven i) :
    ∃ p, SolubleSylowNormalizerPrime i.Model p := by
  by_cases hm : i = .sporadic .m12
  · subst i
    letI : Finite CFSG.Models.Presentations.M12.Model :=
      inferInstanceAs (Finite ((CFSG.Index.sporadic .m12).Model))
    letI : IsSimpleGroup CFSG.Models.Presentations.M12.Model :=
      inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .m12).Model))
    exact ⟨11, of_goodSylowPrime (CFSGMathieuTwelveGoodSylowEleven.goodSylowPrime)⟩
  · exact remaining i hn ⟨hi, hm⟩

theorem normalizer_callback_after_Mathieu23
    (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingGoodSylowIndexAfterMathieuTwentyThree i →
        ∃ p, SolubleSylowNormalizerPrime i.Model p)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingGoodSylowIndexAfterMathieuTwelve i) :
    ∃ p, SolubleSylowNormalizerPrime i.Model p := by
  by_cases hm : i = .sporadic .m23
  · subst i
    letI : Finite CFSG.Models.Presentations.M23.Model :=
      inferInstanceAs (Finite ((CFSG.Index.sporadic .m23).Model))
    letI : IsSimpleGroup CFSG.Models.Presentations.M23.Model :=
      inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .m23).Model))
    exact ⟨23, of_goodSylowPrime (CFSGMathieuTwentyThreeGoodSylowTwentyThree.goodSylowPrime)⟩
  · exact remaining i hn ⟨hi, hm⟩

theorem normalizer_callback_after_Mathieu24
    (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingGoodSylowIndexAfterMathieuTwentyFour i →
        ∃ p, SolubleSylowNormalizerPrime i.Model p)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingGoodSylowIndexAfterMathieuTwentyThree i) :
    ∃ p, SolubleSylowNormalizerPrime i.Model p := by
  by_cases hm : i = .sporadic .m24
  · subst i
    letI : Finite CFSG.Models.Presentations.M24.Model :=
      inferInstanceAs (Finite ((CFSG.Index.sporadic .m24).Model))
    letI : IsSimpleGroup CFSG.Models.Presentations.M24.Model :=
      inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .m24).Model))
    exact ⟨23, of_goodSylowPrime (CFSGMathieuTwentyFourGoodSylowTwentyThree.goodSylowPrime)⟩
  · exact remaining i hn ⟨hi, hm⟩

end SymmetricSubgroupAsymptotics.SolubleSylowNormalizerGeneration
