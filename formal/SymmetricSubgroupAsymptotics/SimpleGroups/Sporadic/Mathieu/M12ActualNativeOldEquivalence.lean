import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.M12ActualNativeOldMap
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.M12Relative12FiniteUpper

/-! SOURCE ONLY pending selected kernel gates. Closed actualCHRR M12 to
OLD AtlasM12 comparison using the concrete oldM11-image twelve-coset cover.
No finiteness, cardinality, simplicity, recognition, or classification premise. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.M12ActualNativeOldEquivalence
abbrev Old := CFSG.Models.Presentations.M12.Model

theorem finite_card_le : Finite Old ∧ Nat.card Old ≤ 95040 :=
  M12Relative12FiniteUpper.finite_card_le

def oldEquivNative : Old ≃* ↥CFSG.Blueprint.NativeSporadic.M12 :=
  M12ActualNativeOldMap.oldEquivNativeOfBound finite_card_le

def actualEquivOld : TauCeti.SporadicName.M12.Group ≃* Old :=
  M12ActualNativeOldMap.actualEquivOldOfBound finite_card_le

theorem card : Nat.card Old = 95040 := by
  apply Nat.le_antisymm finite_card_le.2
  rw [Nat.card_congr oldEquivNative.toEquiv]
  exact CFSG.Sporadic.Bridge.M12.le_card_native

end SymmetricSubgroupAsymptotics.M12ActualNativeOldEquivalence
