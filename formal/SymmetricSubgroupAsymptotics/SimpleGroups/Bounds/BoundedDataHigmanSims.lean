import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicBoundedData
import SymmetricSubgroupAsymptotics.SimpleGroups.UpstreamHigmanSimsNumericalData
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HigmanSims.HigmanSimsActualNativeEquivalenceLegacy
import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.HSFiveLocal

/-! HS: its Sylow 5-subgroup `5 ^ (1 + 2)` gives index at least 50. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedDataHigmanSims
open StrongClassBoundPrimitiveReduction PrimitiveNonaffineBudget

attribute [local irreducible] CFSG.Models.Presentations.HS.relators
  HigmanSimsActualNativeEquivalenceLegacy.equiv
  CFSG.Blueprint.NativeSporadic.seedMonoid CFSG.Blueprint.NativeSporadic.decode
  CFSG.Blueprint.NativeSporadic.HSSeed1 CFSG.Blueprint.NativeSporadic.HSSeed2

theorem budget : Budget 50 ((44352000 / 50 + 1) * 2) := by
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

private theorem nativeCard : Nat.card CFSG.Blueprint.NativeSporadic.HS = 44352000 :=
  CFSG.Sporadic.HS.card_HS

private theorem nativeOuter :
    Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer CFSG.Blueprint.NativeSporadic.HS) ≤ 2 :=
  UpstreamHigmanSimsNumericalData.outer_card_le_two

private theorem nativeFinite : Finite CFSG.Blueprint.NativeSporadic.HS :=
  Nat.finite_of_card_ne_zero (by rw [nativeCard]; decide)

theorem local_data (P : Sylow 5 CFSG.Blueprint.NativeSporadic.HS) :
    CFSG.AGLEmbeddingD2.HeisLocalEq 5 (P : Subgroup CFSG.Blueprint.NativeSporadic.HS) :=
  @CFSG.AGLEmbeddingD2.heisLocalEq_hsP CFSG.Blueprint.NativeSporadic.HS inferInstance nativeFinite
    CFSG.RankThree.Native.hs100Equiv P

theorem nativeIndex {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (e : G ≃* CFSG.Blueprint.NativeSporadic.HS) (K : Subgroup G) (hK : K ≠ ⊤) : 50 ≤ K.index :=
  @SporadicBoundedData.index_of_heisLocalEq_sylow G CFSG.Blueprint.NativeSporadic.HS inferInstance inferInstance
    inferInstance inferInstance e 5 Nat.prime_five local_data K hK

theorem of_native {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (hn : ¬IsMulCommutative G)
    (e : G ≃* CFSG.Blueprint.NativeSporadic.HS) : BoundedData G :=
  @SporadicBoundedData.of_index G CFSG.Blueprint.NativeSporadic.HS inferInstance inferInstance
    inferInstance inferInstance hn e 44352000 2 50
    nativeCard nativeOuter (nativeIndex e) (by decide) budget (by decide)

theorem hs [Finite CFSG.Models.Presentations.HS.Model] [IsSimpleGroup CFSG.Models.Presentations.HS.Model]
    (hn : ¬IsMulCommutative CFSG.Models.Presentations.HS.Model) : BoundedData CFSG.Models.Presentations.HS.Model :=
  of_native hn HigmanSimsActualNativeEquivalenceLegacy.equiv

end SymmetricSubgroupAsymptotics.BoundedDataHigmanSims
