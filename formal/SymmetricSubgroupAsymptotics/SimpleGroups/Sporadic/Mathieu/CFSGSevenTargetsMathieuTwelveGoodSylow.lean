import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGSevenTargetsMathieuElevenComplete
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGMathieuTwelveGoodSylowEleven

/-! The actual pinned M12 good-Sylow proof supplies its good-Sylow tag.
The numerical M12 payload and the four published bundles remain explicit.
This endpoint retains the checked complete M11 reduction. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction

def RemainingGoodSylowIndexAfterMathieuTwelve (i : CFSG.Index) : Prop :=
  RemainingGoodSylowIndexAfterMathieuEleven i ∧ i ≠ .sporadic .m12

theorem goodSylow_callback_after_Mathieu12
    (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingGoodSylowIndexAfterMathieuTwelve i →
        ∃ p, GoodSylowPrime i.Model p)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingGoodSylowIndexAfterMathieuEleven i) :
    ∃ p, GoodSylowPrime i.Model p := by
  by_cases hm : i = .sporadic .m12
  · subst i
    letI : Finite CFSG.Models.Presentations.M12.Model :=
      inferInstanceAs (Finite ((CFSG.Index.sporadic .m12).Model))
    letI : IsSimpleGroup CFSG.Models.Presentations.M12.Model :=
      inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .m12).Model))
    exact ⟨11, CFSGMathieuTwelveGoodSylowEleven.goodSylowPrime⟩
  · exact remaining i hn ⟨hi, hm⟩

end SymmetricSubgroupAsymptotics.CFSGReduction
