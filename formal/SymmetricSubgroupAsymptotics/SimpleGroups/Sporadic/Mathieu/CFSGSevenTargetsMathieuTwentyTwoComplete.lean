import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGSevenTargetsMathieuTwelveComplete
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGMathieuTwentyTwoOuterComplete

/-! Both M22 numerical obligations are now supplied internally. M22 is
absent from the remaining numerical guard, while all M24 refinements and
the21-sporadic good-Sylow guard are retained. Four published bundles and
pinned CFSG remain explicit; this is not a CFSG-only endpoint. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction

def RemainingSufficientSimpleIndexAfterMathieuTwentyTwoComplete (i : CFSG.Index) : Prop :=
  RemainingSufficientSimpleIndexAfterMathieuTwelveComplete i ∧ i ≠ .sporadic .m22

theorem simpleIndex_callback_after_Mathieu22_complete
    (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingSufficientSimpleIndexAfterMathieuTwentyTwoComplete i →
        ModelBoundsAfterMathieuTwentyFourIndexSquare i)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingSufficientSimpleIndexAfterMathieuTwelveComplete i) :
    ModelBoundsAfterMathieuTwentyFourIndexSquare i := by
  by_cases hm : i = .sporadic .m22
  · subst i
    letI : IsSimpleGroup CFSG.Models.Mathieu22 :=
      inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .m22).Model))
    exact CFSGMathieuTwentyTwoOuterComplete.sufficient_outer_budget
  · exact remaining i hn ⟨hi,hm⟩

end SymmetricSubgroupAsymptotics.CFSGReduction
