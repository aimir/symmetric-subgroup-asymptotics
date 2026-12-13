import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicBoundedData
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.McLaughlin.McLJ4HeisLocalNormalizerDispatch
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.JankoFourUpstreamNumericalBounds

/-! J₄: its Sylow 11-subgroup `11 ^ (1 + 2)` gives index at least 242. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedDataJankoFour
open StrongClassBoundPrimitiveReduction PrimitiveNonaffineBudget

theorem budget : Budget 242 ((86775571046077562880 / 242 + 1) * 1) := by
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

private theorem nativeCard : Nat.card CFSG.Blueprint.NativeSporadic.J4 = 86775571046077562880 :=
  CFSG.Sporadic.J4.card_J4

private theorem nativeOuter :
    Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer CFSG.Blueprint.NativeSporadic.J4) ≤ 1 :=
  UpstreamJankoFourNativeEquivalence.outer_card_eq_one.le

theorem nativeIndex {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (e : G ≃* CFSG.Blueprint.NativeSporadic.J4) (K : Subgroup G) (hK : K ≠ ⊤) : 242 ≤ K.index :=
  @SporadicBoundedData.index_of_heisLocal_sylow G CFSG.Blueprint.NativeSporadic.J4 inferInstance inferInstance
    inferInstance inferInstance e 11 (by norm_num) McLJ4HeisLocalNormalizerDispatch.j4_local K hK

theorem of_native {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (hn : ¬IsMulCommutative G)
    (e : G ≃* CFSG.Blueprint.NativeSporadic.J4) : BoundedData G :=
  @SporadicBoundedData.of_index G CFSG.Blueprint.NativeSporadic.J4 inferInstance inferInstance
    inferInstance inferInstance hn e 86775571046077562880 1 242
    nativeCard nativeOuter (nativeIndex e) (by decide) budget (by decide)

theorem j4 [Finite CFSG.Models.Presentations.J4.Model] [IsSimpleGroup CFSG.Models.Presentations.J4.Model]
    (hn : ¬IsMulCommutative CFSG.Models.Presentations.J4.Model) : BoundedData CFSG.Models.Presentations.J4.Model :=
  of_native hn JankoFourUpstreamNumericalBounds.oldEquivNative

end SymmetricSubgroupAsymptotics.BoundedDataJankoFour
