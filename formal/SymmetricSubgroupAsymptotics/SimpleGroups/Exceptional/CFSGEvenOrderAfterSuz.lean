module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.CFSGEvenOrderAfterRu
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Suzuki.CFSGSuzPackedSelectedVectorPeriodTwo

@[expose] public section

/-! Cumulative parity reduction preserving every previous closed branch.
Only actual sporadic Suz is removed from the remaining even-model callback. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction

def RemainingEvenOrderModelAfterSuz (i : CFSG.Index) : Prop :=
  RemainingEvenOrderModelAfterRu i ∧ i ≠ .sporadic .suz

theorem evenOrder_model_or_remaining_after_suz (i : CFSG.Index)
    [IsSimpleGroup i.Model] (hn : ¬IsMulCommutative i.Model) :
    Even (Nat.card i.Model) ∨ RemainingEvenOrderModelAfterSuz i := by
  by_cases hm : i = .sporadic .suz
  · subst i
    exact Or.inl (CFSGSuzPackedSelectedVectorPeriodTwo.even_card hn)
  · rcases evenOrder_model_or_remaining_after_ru i hn with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h,hm⟩

theorem odd_order_solvable_of_cfsg_and_remaining_after_suz
    (hCFSG : CFSG.CFSGClassification)
    (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingEvenOrderModelAfterSuz i →
        Even (Nat.card i.Model))
    (G : Type) [Group G] [Finite G] (hG : Odd (Nat.card G)) : Group.IsSolvable G := by
  apply odd_order_solvable_of_cfsg_even_models hCFSG ?_ G hG
  intro i _ _ hn
  rcases evenOrder_model_or_remaining_after_suz i hn with h | h
  · exact h
  · exact remaining i hn h

end SymmetricSubgroupAsymptotics.CFSGReduction
