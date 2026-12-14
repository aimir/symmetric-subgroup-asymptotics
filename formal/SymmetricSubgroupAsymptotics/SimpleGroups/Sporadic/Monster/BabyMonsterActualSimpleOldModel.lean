import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Monster.BabyMonsterPresentationReverse
import SymmetricSubgroupAsymptotics.SimpleGroups.OldYNumericRelabel
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.CentralKernelDerivedFullCenterEquivalence
import SymmetricSubgroupAsymptotics.GroupTheory.DerivedCenterSandwichEquivalence

/-! The only simplicity instance below is the ACTUAL classified source
instance already present in RemainingCarrierBridges. No recognition,
native matrix faithfulness, order lower bound or new classifier input. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BabyMonsterActualSimpleOldModel
open CFSG CFSG.YGroups

def b433EquivActual : B433 ≃* TauCeti.SporadicName.B.Group :=
  BabyMonsterPresentationReverse.BP.equiv

private theorem actual_perfect : Group.IsPerfect TauCeti.SporadicName.B.Group := by
  letI : Group.IsPerfect R433 := R433.isPerfect
  exact Group.IsPerfect.ofSurjective
    (f := CFSG.Sporadic.Bridge.B.b433Hom.comp R433.toB433)
    (CFSG.Sporadic.Bridge.B.b433Hom_surjective.comp R433.toB433_surjective)

private theorem actual_center
    [IsSimpleGroup TauCeti.SporadicName.B.Group] :
    Subgroup.center TauCeti.SporadicName.B.Group = ⊥ := by
  letI : Group.IsPerfect TauCeti.SporadicName.B.Group := actual_perfect
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal
    (Subgroup.center TauCeti.SporadicName.B.Group) with h|h
  · exact h
  · have hc : commutator TauCeti.SporadicName.B.Group = ⊥ :=
      (commutator_eq_bot_iff_center_eq_top _).mpr h
    exact False.elim (bot_ne_top (hc.symm.trans Group.IsPerfect.commutator_eq_top))

def rawToActual : U433 →* TauCeti.SporadicName.B.Group :=
  b433EquivActual.toMonoidHom.comp BabyMonsterPresentationReverse.BP.q

theorem rawToActual_surjective : Function.Surjective rawToActual :=
  b433EquivActual.surjective.comp (QuotientGroup.mk'_surjective _)

theorem rawToActual_central_kernel : rawToActual.ker ≤ Subgroup.center U433 := by
  intro x hx
  have hx' : rawToActual x = 1 := hx
  have hq : BabyMonsterPresentationReverse.BP.q x = 1 := by
    apply b433EquivActual.injective
    change rawToActual x = b433EquivActual 1
    simpa only [map_one] using hx' 
  have hk : x ∈ Subgroup.normalClosure
      ({F433 2 1 3,F433 3 1 2} : Set U433) := (QuotientGroup.eq_one_iff _).mp hq
  have hn : Subgroup.normalClosure ({F433 2 1 3,F433 3 1 2} : Set U433) ≤
      Subgroup.center U433 := by
    rw [normalClosure_pair_eq_closure,Subgroup.closure_le]
    rintro _ (rfl|rfl)
    · exact F433_213_mem_center
    · exact F433_312_mem_center
  exact hn hk

def oldToActual [IsSimpleGroup TauCeti.SporadicName.B.Group] :
    CFSG.Models.BabyMonster ≃* TauCeti.SporadicName.B.Group := by
  letI : Group.IsPerfect TauCeti.SporadicName.B.Group := actual_perfect
  exact (DerivedCenterSandwichEquivalence.congr OldY433NumericRelabel.equiv.symm).trans
    (CentralKernelDerivedFullCenterEquivalence.derivedFullCenterEquiv
      rawToActual rawToActual_surjective rawToActual_central_kernel actual_center)

def actualEquivOld [IsSimpleGroup TauCeti.SporadicName.B.Group] :
    TauCeti.SporadicName.B.Group ≃* CFSG.Models.BabyMonster := oldToActual.symm


end SymmetricSubgroupAsymptotics.BabyMonsterActualSimpleOldModel
