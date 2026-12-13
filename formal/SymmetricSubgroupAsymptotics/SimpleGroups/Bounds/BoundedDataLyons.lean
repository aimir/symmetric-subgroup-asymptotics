import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicBoundedData
import SymmetricSubgroupAsymptotics.SimpleGroups.SimpleIndexFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyonsLargeSubgroupNumericalData
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyCheckedRowSeedUnitsEquivalence

/-! Ly: the primes 37 and 67 give index at least 134. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedDataLyons
open StrongClassBoundPrimitiveReduction PrimitiveNonaffineBudget SimpleIndexFloor

theorem budget : Budget 134 ((51765179004000000 / 134 + 1) * 2) := by
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

private theorem nativeCard : Nat.card CFSG.Blueprint.NativeSporadic.Ly = 51765179004000000 :=
  CFSG.Sporadic.Ly.card_Ly'

private theorem nativeOuter :
    Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer CFSG.Blueprint.NativeSporadic.Ly) ≤ 2 :=
  LyonsLargeSubgroupNumericalData.outer_card_le_two

theorem floor {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (h : Nat.card G = 51765179004000000) : Floor G 134 := by
  have h0 : Floor G 67 := floor_prime (by norm_num) (by rw [h]; decide)
  have h1 : Floor G 74 := (h0.mono (by decide : 41 ≤ _)).double (p := 37) (by norm_num) (by rw [h]; decide)
    (by decide) (by rw [h]; decide)
  have h2 : Floor G 134 := (h1.mono (by decide : 68 ≤ _)).double (p := 67) (by norm_num) (by rw [h]; decide)
    (by decide) (by rw [h]; decide)
  exact h2

theorem of_native {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (hn : ¬IsMulCommutative G)
    (e : G ≃* CFSG.Blueprint.NativeSporadic.Ly) : BoundedData G :=
  @SporadicBoundedData.of_index G CFSG.Blueprint.NativeSporadic.Ly inferInstance inferInstance
    inferInstance inferInstance hn e 51765179004000000 2 134
    nativeCard nativeOuter (floor ((Nat.card_congr e.toEquiv).trans nativeCard)) (by decide) budget (by decide)

theorem ly [Finite CFSG.Models.MatrixGroups.Ly.Model] [IsSimpleGroup CFSG.Models.MatrixGroups.Ly.Model]
    (hn : ¬IsMulCommutative CFSG.Models.MatrixGroups.Ly.Model) : BoundedData CFSG.Models.MatrixGroups.Ly.Model :=
  of_native hn LyCheckedRowSeedUnitsEquivalence.nativeToOld.symm

end SymmetricSubgroupAsymptotics.BoundedDataLyons
