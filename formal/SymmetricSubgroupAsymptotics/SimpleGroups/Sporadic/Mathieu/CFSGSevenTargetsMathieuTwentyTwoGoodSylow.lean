import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGSevenTargetsMathieuTwentyTwoIndexSquare
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGMathieuTwentyTwoGoodSylowEleven

/-! Actual M22 good-Sylow data remove exactly its tag from the separate
remaining good-Sylow callback. The26-sporadic numerical guard and its
outer-only M22 payload remain explicit, along with the four published
bundles and pinned CFSG. This is not CFSG-only T1. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction

def RemainingGoodSylowIndexAfterMathieuTwentyTwo (i : CFSG.Index) : Prop :=
  RemainingGoodSylowIndexAfterTits i ∧ i≠.sporadic .m22

theorem goodSylow_callback_after_Mathieu22
    (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingGoodSylowIndexAfterMathieuTwentyTwo i →
        ∃ p, GoodSylowPrime i.Model p)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingGoodSylowIndexAfterTits i) :
    ∃ p, GoodSylowPrime i.Model p := by
  by_cases hm : i=.sporadic .m22
  · subst i
    exact ⟨11,CFSGMathieuTwentyTwoGoodSylowEleven.goodSylowPrime⟩
  · exact remaining i hn ⟨hi,hm⟩

end SymmetricSubgroupAsymptotics.CFSGReduction
