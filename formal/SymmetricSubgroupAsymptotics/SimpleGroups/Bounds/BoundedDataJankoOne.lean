import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicBoundedData
import SymmetricSubgroupAsymptotics.SimpleGroups.SimpleIndexFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.JankoOneNumerical266

/-! J₁: `p = 11`, `q = 17` gives index at least 22. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedDataJankoOne
open StrongClassBoundPrimitiveReduction PrimitiveNonaffineBudget SimpleIndexFloor

theorem budget : Budget 22 ((175560 / 22 + 1) * 1) := by
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

private theorem nativeCard : Nat.card CFSG.Blueprint.NativeSporadic.J1 = 175560 :=
  CFSG.Sporadic.J1.card_J1

private theorem nativeOuter :
    Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer CFSG.Blueprint.NativeSporadic.J1) ≤ 1 :=
  CFSG.Sporadic.Schreier.at_j1_schreier.1.le

theorem floor {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (h : Nat.card G = 175560) : Floor G 22 := by
  have h0 : Floor G 19 := floor_prime (by norm_num) (by rw [h]; decide)
  have h1 : Floor G 22 := (h0.mono (by decide : 17 ≤ _)).double (p := 11) (by norm_num) (by rw [h]; decide)
    (by decide) (by rw [h]; decide)
  exact h1

theorem of_native {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (hn : ¬IsMulCommutative G)
    (e : G ≃* CFSG.Blueprint.NativeSporadic.J1) : BoundedData G :=
  @SporadicBoundedData.of_index G CFSG.Blueprint.NativeSporadic.J1 inferInstance inferInstance
    inferInstance inferInstance hn e 175560 1 22
    nativeCard nativeOuter (floor ((Nat.card_congr e.toEquiv).trans nativeCard)) (by decide) budget (by decide)

theorem j1 [Finite CFSG.Models.Presentations.J1.Model] [IsSimpleGroup CFSG.Models.Presentations.J1.Model]
    (hn : ¬IsMulCommutative CFSG.Models.Presentations.J1.Model) : BoundedData CFSG.Models.Presentations.J1.Model :=
  of_native hn JankoOneActualNativeEquivalenceLegacy.equiv

end SymmetricSubgroupAsymptotics.BoundedDataJankoOne
