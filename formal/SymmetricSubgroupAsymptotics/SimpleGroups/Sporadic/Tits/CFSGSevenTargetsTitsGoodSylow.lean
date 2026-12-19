import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Tits.CFSGSevenTargetsTitsIndexSquare
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeF4.CFSGReeFFourBinaryConditionalGoodSylow
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeF4.CFSGReeFFourBinaryOuterSaving

/-! Actual Tits good-Sylow data remove its tag from the remaining
good-Sylow callback. The four published bundles and the separate
simple-index/outer callback remain explicit. This is not CFSG-only T1. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction

theorem tits_goodSylowPrime : GoodSylowPrime CFSG.Models.Tits 2 :=
  CFSGReeFFourBinaryConditionalGoodSylow.tits_goodSylowPrime
    (CFSGReeFFourBinaryOuterSaving.outer_mem_derived 0)

def RemainingGoodSylowIndexAfterTits (i : CFSG.Index) : Prop :=
  RemainingGoodSylowIndexAfterReeFFour i ∧ i ≠ .tits

theorem goodSylow_callback_after_Tits
    (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingGoodSylowIndexAfterTits i →
        ∃ p, GoodSylowPrime i.Model p)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingGoodSylowIndexAfterReeFFour i) :
    ∃ p, GoodSylowPrime i.Model p := by
  by_cases ht : i = .tits
  · subst i
    exact ⟨2, tits_goodSylowPrime⟩
  · exact remaining i hn ⟨hi, ht⟩

end SymmetricSubgroupAsymptotics.CFSGReduction
