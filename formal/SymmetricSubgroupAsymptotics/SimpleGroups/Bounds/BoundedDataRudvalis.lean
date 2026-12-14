import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.NonresidueLineFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Rudvalis.RudvalisFiveLocal
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicBoundedData
import SymmetricSubgroupAsymptotics.SimpleGroups.SectionIndexFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeRuNumerical
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Rudvalis.RuActualNativeMatrixEquivalence

/-! Ru: index at least 50 by `5^(1+2)`, then at least 58 because 29 divides the order and 31 does not. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.BoundedDataRudvalis
open StrongClassBoundPrimitiveReduction PrimitiveNonaffineBudget SimpleIndexFloor

theorem budget : Budget 58 ((145926144000 / 58 + 1) * 1) := by
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

private theorem nativeCard : Nat.card CFSG.Blueprint.NativeSporadic.Ru = 145926144000 := CFSG.Sporadic.Ru.card_Ru

private theorem nativeOuter :
    Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer CFSG.Blueprint.NativeSporadic.Ru) ≤ 1 :=
  NativeRuNumerical.outer_card_eq_one.le

open scoped commutatorElement in
private theorem floor_of_witness {G H : Type} [Group G] [Finite G] [IsSimpleGroup G] [Group H] (e : H ≃* G)
    (hc : Nat.card G = 145926144000)
    (h : ∃ x y h : H, x ^ 5 = 1 ∧ y ^ 5 = 1 ∧ ⁅x, y⁆ ≠ 1 ∧ Commute ⁅x, y⁆ x ∧ Commute ⁅x, y⁆ y ∧
      Nat.card (Subgroup.closure ({x, y} : Set H)) = 5 ^ 3 ∧ h * x * h⁻¹ = x ^ 0 * y ^ 1 * ⁅x, y⁆ ^ 2 ∧
      h * y * h⁻¹ = x ^ 3 * y ^ 0 * ⁅x, y⁆ ^ 4 ∧ h * ⁅x, y⁆ * h⁻¹ = ⁅x, y⁆ ^ 2) : Floor G 58 := by
  obtain ⟨x, y, h, hx, hy, hz, hzx, hzy, hcard, h1, h2, h3⟩ := h
  have : Finite H := Finite.of_equiv G e.symm.toEquiv
  have : Nontrivial H := e.toEquiv.nontrivial
  have : IsSimpleGroup H := IsSimpleGroup.isSimpleGroup_of_surjective (G := G) e.symm.toMonoidHom e.symm.surjective
  have h50 : Floor G 50 := SectionIndexFloor.floor_of_injective
    (NonresidueLineFloor.floor hx hy hz hzx hzy hcard h1 h2 h3) e.toMonoidHom e.injective
  exact (h50.mono (by decide : 31 ≤ 50)).double (p := 29) (by norm_num) (by rw [hc]; decide) (by decide) (by rw [hc]; decide)

theorem of_native {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (hn : ¬IsMulCommutative G)
    (e : G ≃* CFSG.Blueprint.NativeSporadic.Ru) : BoundedData G :=
  @SporadicBoundedData.of_index G CFSG.Blueprint.NativeSporadic.Ru inferInstance inferInstance
    inferInstance inferInstance hn e 145926144000 1 58 nativeCard nativeOuter
    (@floor_of_witness G CFSG.Blueprint.NativeSporadic.Ru inferInstance inferInstance inferInstance inferInstance e.symm
      ((Nat.card_congr e.toEquiv).trans nativeCard) RudvalisFiveLocal.witness)
    (by decide) budget (by decide)

theorem ru [Finite CFSG.Models.MatrixGroups.Ru.Model] [IsSimpleGroup CFSG.Models.MatrixGroups.Ru.Model]
    (hn : ¬IsMulCommutative CFSG.Models.MatrixGroups.Ru.Model) : BoundedData CFSG.Models.MatrixGroups.Ru.Model :=
  of_native hn RuActualNativeMatrixEquivalence.nativeToOld.symm

end SymmetricSubgroupAsymptotics.BoundedDataRudvalis
