import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.Suzuki.SuzukiInvolution
import SymmetricSubgroupAsymptotics.SimpleGroups.InvolutionMotion
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicBoundedData
import SymmetricSubgroupAsymptotics.SimpleGroups.SectionIndexFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Suzuki.SuzNumericalData22880
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Suzuki.SuzCheckedRowSeedUnitsEquivalence

/-! Suz: index at least 64, because an involution moves at least 64 points in every nontrivial action. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.BoundedDataSuzuki
open StrongClassBoundPrimitiveReduction PrimitiveNonaffineBudget SimpleIndexFloor

theorem budget : Budget 64 ((448345497600 / 64 + 1) * 2) := by
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

private theorem floor_of_witness {G H : Type} [Group G] [Finite G] [IsSimpleGroup G] [Group H] (e : H ≃* G)
    (h : ∃ (ι : (Fin 5 → ElementaryMotion.Two) →* H) (z : H), z * z = 1 ∧ z ≠ 1 ∧ (∀ v, ι v * z = z * ι v) ∧
      ∀ v, v ≠ 1 → ∃ f, f * z = z * f ∧ f * ι v * f⁻¹ = ι v * z) : Floor G 64 := by
  obtain ⟨ι, z, hz, hz1, hc, hf⟩ := h
  have : Finite H := Finite.of_equiv G e.symm.toEquiv
  have : Nontrivial H := e.toEquiv.nontrivial
  have : IsSimpleGroup H := IsSimpleGroup.isSimpleGroup_of_surjective (G := G) e.symm.toMonoidHom e.symm.surjective
  have h64 := InvolutionMotion.floor ι hf hc hz hz1
  have hcard : 2 * Nat.card (Fin 5 → ElementaryMotion.Two) = 64 := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    norm_num
  rw [hcard] at h64
  exact SectionIndexFloor.floor_of_injective h64 e.toMonoidHom e.injective

theorem of_native {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (hn : ¬IsMulCommutative G)
    (e : G ≃* CFSG.Blueprint.NativeSporadic.Suz) : BoundedData G :=
  @SporadicBoundedData.of_index G CFSG.Blueprint.NativeSporadic.Suz inferInstance inferInstance
    inferInstance inferInstance hn e 448345497600 2 64 CFSG.Sporadic.Suz.card_Suz SuzNumericalData22880.outer_card_le_two
    (@floor_of_witness G CFSG.Blueprint.NativeSporadic.Suz inferInstance inferInstance inferInstance inferInstance e.symm
      SuzukiInvolution.witness)
    (by decide) budget (by decide)

theorem suz [Finite CFSG.Models.MatrixGroups.Suz.Model] [IsSimpleGroup CFSG.Models.MatrixGroups.Suz.Model]
    (hn : ¬IsMulCommutative CFSG.Models.MatrixGroups.Suz.Model) : BoundedData CFSG.Models.MatrixGroups.Suz.Model :=
  of_native hn SuzCheckedRowSeedUnitsEquivalence.nativeToOld.symm

end SymmetricSubgroupAsymptotics.BoundedDataSuzuki
