import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGSevenTargetsMathieuElevenIndexSquare
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGMathieuElevenOuterBound

/-! Both actual pinned M11 numerical obligations are supplied internally.
The numerical guard now excludes M11; its M22 payload still asks only for
the sufficient outer budget. The good-Sylow guard remains the checked
24-sporadic guard. Four published bundles and pinned CFSG are unchanged;
this is not a CFSG-only endpoint. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction

def RemainingSufficientSimpleIndexAfterMathieuEleven (i : CFSG.Index) : Prop :=
  RemainingSufficientSimpleIndexAfterTits i ∧ i ≠ .sporadic .m11

theorem simpleIndex_callback_after_Mathieu11_complete
    (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingSufficientSimpleIndexAfterMathieuEleven i →
        ModelBoundsAfterMathieuTwentyTwoIndexSquare i)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingSufficientSimpleIndexAfterTits i) :
    ModelBoundsAfterMathieuElevenIndexSquare i := by
  by_cases hm : i = .sporadic .m11
  · subst i
    letI : Finite CFSG.Models.Presentations.M11.Model :=
      inferInstanceAs (Finite ((CFSG.Index.sporadic .m11).Model))
    letI : IsSimpleGroup CFSG.Models.Presentations.M11.Model :=
      inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .m11).Model))
    exact CFSGMathieuElevenOuterBound.sufficient_outer_budget
  · have h := remaining i hn ⟨hi,hm⟩
    cases i <;> try exact h
    next s hfinite hsimple =>
      cases s <;> try exact h
      next => exact (hm rfl).elim

end SymmetricSubgroupAsymptotics.CFSGReduction
