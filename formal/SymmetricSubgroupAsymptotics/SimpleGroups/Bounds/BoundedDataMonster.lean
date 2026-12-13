import SymmetricSubgroupAsymptotics.SimpleGroups.ExtraspecialSubgroupFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicSectionFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.ActualRawMonsterSimpleIndex
import CFSG.Monster.Existence.TwoB

/-! The Monster contains an extraspecial group of order `2 ^ 25`, so its proper subgroups have index at least 8192.
The model is the simple section of the Y443 group, as in the classification used by the corollaries. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedDataMonster
open PrimitiveSocleRawStructure PrimitiveNonaffineBudget StrongClassBoundPrimitiveReduction SimpleIndexFloor
open ActualRawMonsterOneFactorOrdinary
open ActualRawMonsterSimpleIndex hiding Gmat
open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Existence

abbrev order : ℕ := 808017424794512875886459904961710757005754368000000000

theorem gmat_card : Nat.card Gmat = order := by
  rw [CFSG.Monster.AxisCount.HS.natCard_Gmat, CFSG.Monster.AxisCount.Baby.natCard_Cgen,
    CFSG.Monster.AxisCount.natCard_Jstar]
  norm_num

/-- The Y443 model, when simple, is the matrix group. -/
def derivedEquiv [IsSimpleGroup Raw.Derived] : Raw.Derived ≃* Gmat :=
  MulEquiv.ofBijective gmatQuotient ⟨by
    rw [← MonoidHom.ker_eq_bot_iff]
    refine (gmatQuotient.normal_ker.eq_bot_or_eq_top).resolve_right fun h => ?_
    have h1 : Nat.card Gmat = 1 := by
      have : Subsingleton Gmat := ⟨fun a b => by
        obtain ⟨x, rfl⟩ := gmatQuotient_surjective a
        obtain ⟨y, rfl⟩ := gmatQuotient_surjective b
        have hx : x ∈ gmatQuotient.ker := h ▸ Subgroup.mem_top x
        have hy : y ∈ gmatQuotient.ker := h ▸ Subgroup.mem_top y
        rw [MonoidHom.mem_ker.mp hx, MonoidHom.mem_ker.mp hy]⟩
      exact Nat.card_unique
    rw [gmat_card] at h1
    exact absurd h1 (by decide), gmatQuotient_surjective⟩

def twoLocal : CFSG.Monster.Visible.rhoQvis →* Gmat :=
  (Subgroup.inclusion Hmat_le_Gmat).comp (Subgroup.subtype _)

theorem floor {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (e : Gmat ≃* G) : Floor G 8192 :=
  ExtraspecialSubgroupFloor.floor (n := 12) Nat.prime_two isExtraspecialPGroup_rhoQvis natCard_rhoQvis
    (e.toMonoidHom.comp twoLocal)
    (e.injective.comp ((Subgroup.inclusion_injective Hmat_le_Gmat).comp (Subgroup.subtype_injective _)))

theorem budget : Budget 400 ((order / 400 + 1) * 1) := by
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

theorem derived [Finite Raw.Derived] [IsSimpleGroup Raw.Derived] (hn : ¬IsMulCommutative Raw.Derived) :
    BoundedData Raw.Derived :=
  SporadicSectionFloor.boundedData hn order 1 400 ((Nat.card_congr derivedEquiv.toEquiv).trans gmat_card)
    raw_outer_card_eq_one.le ((floor derivedEquiv.symm).mono (by decide)) (by decide) budget (by decide)

end SymmetricSubgroupAsymptotics.BoundedDataMonster
