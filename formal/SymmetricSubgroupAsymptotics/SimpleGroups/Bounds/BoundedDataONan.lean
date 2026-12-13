import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicBoundedData
import SymmetricSubgroupAsymptotics.SimpleGroups.SimpleIndexFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONanNumericalViaOuterFour

/-! O'N: the primes 19 and 31 give index at least 62. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedDataONan
open StrongClassBoundPrimitiveReduction PrimitiveNonaffineBudget SimpleIndexFloor

theorem budget : Budget 62 ((460815505920 / 62 + 1) * 4) := by
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

private theorem nativeCard : Nat.card CFSG.Blueprint.NativeSporadic.ON = 460815505920 :=
  CFSG.Sporadic.ON.card_ON_eq

private theorem nativeOuter :
    Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer CFSG.Blueprint.NativeSporadic.ON) ≤ 4 :=
  Nat.le_of_dvd (by decide) CFSG.Sporadic.ONOddCore.r3e_on_outer_order_divides_four.1

theorem floor {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (h : Nat.card G = 460815505920) : Floor G 62 := by
  have h0 : Floor G 31 := floor_prime (by norm_num) (by rw [h]; decide)
  have h1 : Floor G 38 := (h0.mono (by decide : 29 ≤ _)).double (p := 19) (by norm_num) (by rw [h]; decide)
    (by decide) (by rw [h]; decide)
  have h2 : Floor G 62 := (h1.mono (by decide : 34 ≤ _)).double (p := 31) (by norm_num) (by rw [h]; decide)
    (by decide) (by rw [h]; decide)
  exact h2

theorem of_native {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (hn : ¬IsMulCommutative G)
    (e : G ≃* CFSG.Blueprint.NativeSporadic.ON) : BoundedData G :=
  @SporadicBoundedData.of_index G CFSG.Blueprint.NativeSporadic.ON inferInstance inferInstance
    inferInstance inferInstance hn e 460815505920 4 62
    nativeCard nativeOuter (floor ((Nat.card_congr e.toEquiv).trans nativeCard)) (by decide) budget (by decide)

theorem onan [Finite CFSG.Models.MatrixGroups.ON.Model] [IsSimpleGroup CFSG.Models.MatrixGroups.ON.Model]
    (hn : ¬IsMulCommutative CFSG.Models.MatrixGroups.ON.Model) : BoundedData CFSG.Models.MatrixGroups.ON.Model :=
  of_native hn ONanCheckedRowSeedUnitsEquivalence.nativeToOld.symm

end SymmetricSubgroupAsymptotics.BoundedDataONan
