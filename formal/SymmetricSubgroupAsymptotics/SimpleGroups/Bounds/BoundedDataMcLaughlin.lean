import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicBoundedData
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.McLaughlin.McLJ4HeisLocalNormalizerDispatch
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.McLaughlin.McLaughlinNumericalData275
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.McLaughlin.McLaughlinOriginalNativeOfSimple

/-! McL: its Sylow 5-subgroup `5 ^ (1 + 2)` gives index at least 50. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedDataMcLaughlin
open StrongClassBoundPrimitiveReduction PrimitiveNonaffineBudget

attribute [local irreducible] CFSG.Models.Presentations.McL.relators
  CFSG.Blueprint.NativeSporadic.seedMonoid CFSG.Blueprint.NativeSporadic.decode
  CFSG.Blueprint.NativeSporadic.McLSeed1 CFSG.Blueprint.NativeSporadic.McLSeed2

theorem budget : Budget 50 ((898128000 / 50 + 1) * 2) := by
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

private theorem nativeCard : Nat.card CFSG.Blueprint.NativeSporadic.McL = 898128000 :=
  CFSG.Sporadic.McL.card_McL

private theorem nativeOuter :
    Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer CFSG.Blueprint.NativeSporadic.McL) ≤ 2 :=
  McLaughlinNumericalData275.outer_card_le_two

theorem nativeIndex {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (e : G ≃* CFSG.Blueprint.NativeSporadic.McL) (K : Subgroup G) (hK : K ≠ ⊤) : 50 ≤ K.index :=
  @SporadicBoundedData.index_of_heisLocal_sylow G CFSG.Blueprint.NativeSporadic.McL inferInstance inferInstance
    inferInstance inferInstance e 5 Nat.prime_five McLJ4HeisLocalNormalizerDispatch.mcl_local K hK

theorem of_native {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (hn : ¬IsMulCommutative G)
    (e : G ≃* CFSG.Blueprint.NativeSporadic.McL) : BoundedData G :=
  @SporadicBoundedData.of_index G CFSG.Blueprint.NativeSporadic.McL inferInstance inferInstance
    inferInstance inferInstance hn e 898128000 2 50
    nativeCard nativeOuter (nativeIndex e) (by decide) budget (by decide)

theorem mcl [Finite CFSG.Models.Presentations.McL.Model] [IsSimpleGroup CFSG.Models.Presentations.McL.Model]
    (hn : ¬IsMulCommutative CFSG.Models.Presentations.McL.Model) : BoundedData CFSG.Models.Presentations.McL.Model :=
  of_native hn McLaughlinOriginalNativeOfSimple.equiv

end SymmetricSubgroupAsymptotics.BoundedDataMcLaughlin
