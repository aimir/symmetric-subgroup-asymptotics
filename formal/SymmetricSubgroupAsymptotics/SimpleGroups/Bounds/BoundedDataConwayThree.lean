import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicBoundedData
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.CubicWitnessFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.SectionIndexFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CoThreeNumericalData276
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CoThreeActualNativeMatrixEquivalence
import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsF2
import Certificates.Certificate14994

/-! Co3: the subgroup `5^(1+2)` and an element that acts on it with order divisible by 3 give index at least 75. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedDataConwayThree
open StrongClassBoundPrimitiveReduction PrimitiveNonaffineBudget SimpleIndexFloor
open CFSG.SectionRank CFSG.SectionRank.Native

theorem budget : Budget 75 ((495766656000 / 75 + 1) * 2) := by
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

private theorem nativeCard : Nat.card CFSG.Blueprint.NativeSporadic.Co3 = 495766656000 :=
  CFSG.Sporadic.Schreier.Co3.card_Co3_of_perm

private theorem nativeOuter :
    Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer CFSG.Blueprint.NativeSporadic.Co3) ≤ 2 :=
  CoThreeNumericalData276.outer_card_le_two

open scoped commutatorElement in
/-- The shape of AxiomMath's checked witness for the prime 5. -/
def Witness (H : Type) [Group H] : Prop :=
  ∃ x y h : H, x ^ 5 = 1 ∧ y ^ 5 = 1 ∧ ⁅x, y⁆ ≠ 1 ∧ Commute ⁅x, y⁆ x ∧ Commute ⁅x, y⁆ y ∧
    Nat.card (Subgroup.closure ({x, y} : Set H)) = 5 ^ 3 ∧ h * x * h⁻¹ = x ^ 1 * y ^ 2 * ⁅x, y⁆ ^ 2 ∧
    h * y * h⁻¹ = x ^ 2 * y ^ 2 * ⁅x, y⁆ ^ 4 ∧ h * ⁅x, y⁆ * h⁻¹ = ⁅x, y⁆ ^ 3

theorem witness : Witness CFSG.Blueprint.NativeSporadic.Co3 :=
  (spec2 22).cubic_of_check co3MultData Certificates.certificate14994

private theorem floor_of_witness {G H : Type} [Group G] [Finite G] [IsSimpleGroup G] [Group H] (e : H ≃* G)
    (h : Witness H) : Floor G 75 := by
  obtain ⟨x, y, g, hx, hy, hz, hzx, hzy, hc, h1, h2, h3⟩ := h
  have : Finite H := Finite.of_equiv G e.symm.toEquiv
  have : Nontrivial H := e.toEquiv.nontrivial
  have : IsSimpleGroup H := IsSimpleGroup.isSimpleGroup_of_surjective (G := G) e.symm.toMonoidHom e.symm.surjective
  exact SectionIndexFloor.floor_of_injective (CubicWitnessFloor.floor_seventyFive hx hy hz hzx hzy hc h1 h2 h3)
    e.toMonoidHom e.injective

theorem of_native {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (hn : ¬IsMulCommutative G)
    (e : G ≃* CFSG.Blueprint.NativeSporadic.Co3) : BoundedData G :=
  @SporadicBoundedData.of_index G CFSG.Blueprint.NativeSporadic.Co3 inferInstance inferInstance
    inferInstance inferInstance hn e 495766656000 2 75 nativeCard nativeOuter
    (@floor_of_witness G CFSG.Blueprint.NativeSporadic.Co3 inferInstance inferInstance inferInstance inferInstance e.symm witness)
    (by decide) budget (by decide)

theorem co3 [Finite CFSG.Models.MatrixGroups.Co3.Model] [IsSimpleGroup CFSG.Models.MatrixGroups.Co3.Model]
    (hn : ¬IsMulCommutative CFSG.Models.MatrixGroups.Co3.Model) : BoundedData CFSG.Models.MatrixGroups.Co3.Model :=
  of_native hn CoThreeActualNativeMatrixEquivalence.nativeToOld.symm

end SymmetricSubgroupAsymptotics.BoundedDataConwayThree
