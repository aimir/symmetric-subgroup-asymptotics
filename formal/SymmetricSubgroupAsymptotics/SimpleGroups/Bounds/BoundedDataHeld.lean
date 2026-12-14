import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicBoundedData
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.CubicWitnessFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.SectionIndexFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Held.HeldNumericalData8330
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Held.HeldJankoFourOriginalNativeNormalizerEquivalences
import CFSG.LocalAnalysis.SectionRank.Sporadic.HeLocal

/-! He: the subgroup `7^(1+2)` gives index at least 49. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedDataHeld
open StrongClassBoundPrimitiveReduction PrimitiveNonaffineBudget SimpleIndexFloor

theorem budget : Budget 49 ((4030387200 / 49 + 1) * 2) := by
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

private theorem nativeCard : Nat.card CFSG.Blueprint.NativeSporadic.He = 4030387200 := CFSG.Sporadic.He.card_He

private theorem nativeOuter :
    Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer CFSG.Blueprint.NativeSporadic.He) ≤ 2 :=
  HeldNumericalData8330.outer_card_le_two

open scoped commutatorElement in
private theorem floor_of_witness {G H : Type} [Group G] [Finite G] [IsSimpleGroup G] [Group H] (e : H ≃* G)
    (h : ∃ x y g : H, x ^ 7 = 1 ∧ y ^ 7 = 1 ∧ ⁅x, y⁆ ≠ 1 ∧ Commute ⁅x, y⁆ x ∧ Commute ⁅x, y⁆ y ∧
      Nat.card (Subgroup.closure ({x, y} : Set H)) = 7 ^ 3 ∧ g * x * g⁻¹ = x ^ 2 * y ^ 0 * ⁅x, y⁆ ^ 3 ∧
      g * y * g⁻¹ = x ^ 0 * y ^ 1 * ⁅x, y⁆ ^ 0 ∧ g * ⁅x, y⁆ * g⁻¹ = ⁅x, y⁆ ^ 2) : Floor G 49 := by
  obtain ⟨x, y, -, -, -, hz, -, -, hc, -⟩ := h
  have : Finite H := Finite.of_equiv G e.symm.toEquiv
  have : Nontrivial H := e.toEquiv.nontrivial
  have : IsSimpleGroup H := IsSimpleGroup.isSimpleGroup_of_surjective (G := G) e.symm.toMonoidHom e.symm.surjective
  exact SectionIndexFloor.floor_of_injective (CubicWitnessFloor.floor (by norm_num) hz hc) e.toMonoidHom e.injective

theorem of_native {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (hn : ¬IsMulCommutative G)
    (e : G ≃* CFSG.Blueprint.NativeSporadic.He) : BoundedData G :=
  @SporadicBoundedData.of_index G CFSG.Blueprint.NativeSporadic.He inferInstance inferInstance
    inferInstance inferInstance hn e 4030387200 2 49 nativeCard nativeOuter
    (@floor_of_witness G CFSG.Blueprint.NativeSporadic.He inferInstance inferInstance inferInstance inferInstance e.symm
      CFSG.SectionRank.He_sylow7_cubic_witness)
    (by decide) budget (by decide)

theorem he [Finite CFSG.Models.Presentations.He.Model] [IsSimpleGroup CFSG.Models.Presentations.He.Model]
    (hn : ¬IsMulCommutative CFSG.Models.Presentations.He.Model) : BoundedData CFSG.Models.Presentations.He.Model :=
  of_native hn HeldJankoFourOriginalNativeNormalizerEquivalences.held

end SymmetricSubgroupAsymptotics.BoundedDataHeld
