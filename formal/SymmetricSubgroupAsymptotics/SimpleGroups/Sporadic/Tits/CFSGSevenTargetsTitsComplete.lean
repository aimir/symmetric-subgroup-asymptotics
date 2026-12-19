import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Tits.CFSGSevenTargetsTitsGoodSylow
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Tits.CFSGTitsCompleteOuterBudget

/-! Both actual Tits model obligations are proved.  The optional endpoint
now retains only sporadic model callbacks, in addition to the unchanged
four published bundles and pinned CFSG. This is not CFSG-only T1. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction

def RemainingSufficientSimpleIndexAfterTits (i : CFSG.Index) : Prop :=
  RemainingSufficientSimpleIndexAfterReeFFourOuter i ∧ i≠.tits

theorem simpleIndex_callback_after_Tits
    (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingSufficientSimpleIndexAfterTits i →
        ModelBoundsAfterTitsIndexSquare i)
    (i : CFSG.Index) [Finite i.Model] [hsimple : IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model)
    (hi : RemainingSufficientSimpleIndexAfterReeFFourOuter i) :
    ModelBoundsAfterTitsIndexSquare i := by
  by_cases ht : i=.tits
  · subst i
    letI : IsSimpleGroup CFSG.Models.Tits := hsimple
    exact CFSGTitsCompleteOuterBudget.tits_sufficient_outer_budget
  · exact remaining i hn ⟨hi,ht⟩

end SymmetricSubgroupAsymptotics.CFSGReduction
