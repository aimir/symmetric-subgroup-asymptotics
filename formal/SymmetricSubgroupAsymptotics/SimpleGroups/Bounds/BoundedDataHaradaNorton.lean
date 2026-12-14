import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicBoundedData
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNThreeLocalFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNCheckedRowSeedUnitsEquivalence
import CFSG.Sporadic.HNSchreier.FullAut
import CFSG.Sporadic.Recognition.HNMult3Cert

/-! HN: the subgroup `3^(1+4) : 5` gives index at least 135. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedDataHaradaNorton
open StrongClassBoundPrimitiveReduction PrimitiveNonaffineBudget SimpleIndexFloor CFSG.Sporadic.Recognition.HNMult3
  CFSG.Sporadic.GLQ.HNTwoRank

attribute [local irreducible] CFSG.Blueprint.NativeSporadic.seedMonoid

theorem budget : Budget 135 ((273030912000000 / 135 + 1) * 2) := by
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

private theorem nativeCard : Nat.card CFSG.Blueprint.NativeSporadic.HN = 273030912000000 := CFSG.Sporadic.HN.card_HN

private theorem nativeOuter :
    Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer CFSG.Blueprint.NativeSporadic.HN) ≤ 2 :=
  CFSG.Sporadic.HNSchreier.card_outer_HN.le

private theorem commFacts (i : Fin 3) : FreeGroup.lift gN (FreeGroup.mk (hn3Cw i)) = gN i := by
  by_cases h : hn3Ord i = 0
  · exact hn3_rels_of_certificate.2.1 i h
  · rw [hn3Cw, if_neg h]
    exact FreeGroup.lift_apply_of

private theorem floor_aux {G H A : Type} [Group G] [Finite G] [IsSimpleGroup G] [Group H] [Group A] (e : G ≃* H)
    (J' : Subgroup A) (f : H ≃* J') (a : Fin 3 → A) (ha : ∀ i, a i ∈ J')
    (h : ∀ j : G →* A, Function.Injective j → (∀ i, a i ∈ j.range) → Floor G 135) : Floor G 135 :=
  h (J'.subtype.comp (e.trans f).toMonoidHom) (J'.subtype_injective.comp (e.trans f).injective) fun i =>
    ⟨(e.trans f).symm ⟨a i, ha i⟩, by
      change (((e.trans f) ((e.trans f).symm ⟨a i, ha i⟩) : J') : A) = a i
      rw [MulEquiv.apply_symm_apply]⟩

theorem of_native {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (hn : ¬IsMulCommutative G)
    (e : G ≃* CFSG.Blueprint.NativeSporadic.HN) : BoundedData G :=
  @SporadicBoundedData.of_index G CFSG.Blueprint.NativeSporadic.HN inferInstance inferInstance
    inferInstance inferInstance hn e 273030912000000 2 135 nativeCard nativeOuter
    (@floor_aux G CFSG.Blueprint.NativeSporadic.HN GLHN inferInstance inferInstance inferInstance inferInstance
      inferInstance e J hnEquivJ gN (fun i => Nsub_le_J (Subgroup.subset_closure ⟨i, rfl⟩))
      fun j hj ha => HNThreeLocalFloor.floor j hj gN ha hn3_rels_of_certificate.1 commFacts hn3_rels_of_certificate.2.2
        hn3_card_ge_of_certificate hn3_cover_of_certificate.1 hn3_cover_of_certificate.2)
    (by decide) budget (by decide)

theorem hn [Finite CFSG.Models.MatrixGroups.HN.Model] [IsSimpleGroup CFSG.Models.MatrixGroups.HN.Model]
    (hn : ¬IsMulCommutative CFSG.Models.MatrixGroups.HN.Model) : BoundedData CFSG.Models.MatrixGroups.HN.Model :=
  of_native hn HNCheckedRowSeedUnitsEquivalence.nativeToOld.symm

end SymmetricSubgroupAsymptotics.BoundedDataHaradaNorton
