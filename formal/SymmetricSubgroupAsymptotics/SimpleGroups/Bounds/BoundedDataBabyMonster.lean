import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.FischerIndexFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactBabyMonsterIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.Fi23OldNativeFromActual
import SymmetricSubgroupAsymptotics.SimpleGroups.OldYNumericRelabel
import CFSG.YGroups.Exact.Y432

/-! The Baby Monster contains `Fi₂₃`: the Y432 group has order `2|Fi₂₃|` and its image in the Y433 quotient has order
`|Fi₂₃|`, so the kernel is central and the simple section of the Y432 group is a section of the image. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedDataBabyMonster
open PrimitiveSocleRawStructure PrimitiveNonaffineBudget StrongClassBoundPrimitiveReduction SimpleIndexFloor
open SporadicHypotheses CFSG.YGroups
attribute [local irreducible] oldBabyEquivB433 oldBabyEquivNative Fi23OldNativeFromActual.nativeToOld

theorem le_center_of_card_two {G : Type*} [Group G] (W : Subgroup G) [W.Normal] (h : Nat.card W = 2) :
    W ≤ Subgroup.center G := by
  intro w hw
  refine Subgroup.mem_center_iff.mpr fun g => ?_
  by_cases h1 : w = 1
  · rw [h1, mul_one, one_mul]
  · have hc : g * w * g⁻¹ ∈ W := (inferInstance : W.Normal).conj_mem w hw g
    have hc1 : g * w * g⁻¹ ≠ 1 := fun he => h1 (by
      rw [mul_inv_eq_one] at he
      exact mul_eq_left.mp he)
    obtain ⟨x, y, hxy, hall⟩ := Nat.card_eq_two_iff.mp h
    have key : ∀ a b : W, a ≠ 1 → b ≠ 1 → a = b := by
      intro a b ha hb
      have h1' : (1 : W) ∈ ({x, y} : Set W) := hall ▸ Set.mem_univ _
      have ha' : a ∈ ({x, y} : Set W) := hall ▸ Set.mem_univ _
      have hb' : b ∈ ({x, y} : Set W) := hall ▸ Set.mem_univ _
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1' ha' hb'
      rcases h1' with h1' | h1' <;> rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;>
        first
          | exact ha'.trans hb'.symm
          | exact absurd (ha'.trans h1'.symm) ha
          | exact absurd (hb'.trans h1'.symm) hb
    have h2 := key ⟨g * w * g⁻¹, hc⟩ ⟨w, hw⟩ (fun he => hc1 (congrArg Subtype.val he))
      (fun he => h1 (congrArg Subtype.val he))
    have h3 : g * w * g⁻¹ = w := congrArg Subtype.val h2
    rwa [mul_inv_eq_iff_eq_mul] at h3

theorem ker_psi_card : Nat.card (DCE.B433.psi).ker = 2 := by
  have h := Subgroup.card_ker_mul_card_range DCE.B433.psi
  rw [b433_psi_card, card_y432] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4089470473293004800) (h.trans (by decide))

/-- The simple section of the Y432 group is `Fi₂₃`. -/
def sectionEquiv : CFSG.Models.Fischer23 ≃*
    (commutator (YGroup 4 3 2) ⧸ Subgroup.center (commutator (YGroup 4 3 2))) :=
  (DerivedCenterSandwichEquivalence.congr OldY432NumericRelabel.equiv).symm

private theorem fi23_simple : IsSimpleGroup CFSG.Blueprint.NativeSporadic.Fi23 := CFSG.Sporadic.Fi23.isSimpleGroup_Fi23

private theorem simple_of {G H : Type*} [Group G] [Group H] (h : IsSimpleGroup G) (e : G ≃* H) : IsSimpleGroup H :=
  @MulEquiv.isSimpleGroup H _ G _ h e.symm

theorem old23_simple : IsSimpleGroup CFSG.Models.Fischer23 :=
  @simple_of CFSG.Blueprint.NativeSporadic.Fi23 CFSG.Models.Fischer23 inferInstance inferInstance fi23_simple
    Fi23OldNativeFromActual.nativeToOld

theorem old23_finite : Finite CFSG.Models.Fischer23 :=
  Nat.finite_of_card_ne_zero (by
    rw [← Nat.card_congr Fi23OldNativeFromActual.nativeToOld.toEquiv, CFSG.Sporadic.Fi23.card_Fi23]
    decide)

theorem floor [Finite OldBaby] [IsSimpleGroup OldBaby] : Floor OldBaby 192 := by
  have := old23_simple
  have := old23_finite
  let ι : commutator (YGroup 4 3 2) →* OldBaby :=
    oldBabyEquivB433.symm.toMonoidHom.comp (DCE.B433.psi.comp (Subgroup.subtype _))
  let φ : commutator (YGroup 4 3 2) →* CFSG.Models.Fischer23 :=
    sectionEquiv.symm.toMonoidHom.comp (QuotientGroup.mk' _)
  refine SectionIndexFloor.floor_of_section (FischerIndexFloor.fi23 Fi23OldNativeFromActual.nativeToOld) ι φ
    (sectionEquiv.symm.surjective.comp (QuotientGroup.mk'_surjective _)) ?_
  intro x hx
  have h1 : (x : YGroup 4 3 2) ∈ DCE.B433.psi.ker := by
    have h2 : oldBabyEquivB433.symm (DCE.B433.psi x) = 1 := hx
    exact (MulEquiv.map_eq_one_iff _).mp h2
  have h3 := le_center_of_card_two _ ker_psi_card h1
  have h4 : x ∈ Subgroup.center (commutator (YGroup 4 3 2)) :=
    Subgroup.mem_center_iff.mpr fun g => Subtype.ext (Subgroup.mem_center_iff.mp h3 g)
  rw [MonoidHom.mem_ker]
  change sectionEquiv.symm (QuotientGroup.mk' _ x) = 1
  rw [MulEquiv.map_eq_one_iff]
  exact (QuotientGroup.eq_one_iff x).mpr h4

theorem budget : Budget 192 ((4154781481226426191177580544000000 / 192 + 1) * 2) := by
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

theorem baby_card : Nat.card OldBaby = 4154781481226426191177580544000000 := by
  rw [Nat.card_congr oldBabyEquivB433.toEquiv]
  exact le_antisymm B433_finite_card_le.2 Y443Edge.B433_card_ge

theorem baby [Finite OldBaby] [IsSimpleGroup OldBaby] (hn : ¬IsMulCommutative OldBaby) : BoundedData OldBaby :=
  SporadicSectionFloor.boundedData hn 4154781481226426191177580544000000 2 192 baby_card baby_old_outer_le_two
    floor (by decide) budget (by decide)

end SymmetricSubgroupAsymptotics.BoundedDataBabyMonster
