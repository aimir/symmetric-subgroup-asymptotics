import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.Fi23ActualPresentationToYQuotient
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.CentralKernelDerivedFullCenterEquivalence
noncomputable section
namespace SymmetricSubgroupAsymptotics.Fi23ActualDerivedCenterComparison
open CFSG.YGroups CFSG.Sporadic.Recognition.YCover
open CFSG.Sporadic.Recognition.Fi23Multiplier
local notation "P" => TauCeti.Sporadic.fi23Presentation

/-- The real order-two kernel belongs to the literal Y432 quotient, not to a group name. -/
theorem quotient_kernel_central :
    (quotMk F432Alt).ker ≤ Subgroup.center (YGroup 4 3 2) := by
  apply CentralKernelDerivedFullCenterEquivalence.normal_two_le_center
  have he : (quotMk F432Alt).ker=rho432F.ker := by
    change (QuotientGroup.mk' (Subgroup.normalClosure {F432Alt})).ker=rho432F.ker
    rw [QuotientGroup.ker_mk']
    exact normalClosure_F432Alt
  rw [he]
  exact card_ker_rho432F

theorem quotient_center_bot [IsSimpleGroup (P).Group]
    (hn : ¬IsMulCommutative (P).Group) : Subgroup.center R432=⊥ := by
  let e := Fi23ActualPresentationToYQuotient.equiv
  letI : IsSimpleGroup R432 := e.symm.isSimpleGroup
  have hnon : ¬IsMulCommutative R432 := by
    intro hc
    apply hn
    apply IsMulCommutative.of_comm
    intro x y
    apply e.injective
    simpa only [map_mul] using hc.is_comm.comm (e x) (e y)
  rcases (inferInstance : (Subgroup.center R432).Normal).eq_bot_or_eq_top with h|h
  · exact h
  · exact (hnon (Subgroup.center_eq_top_iff.mp h)).elim

/-- Actual source simplicity/noncommutativity is inherited from classification.
The historical model is never assumed simple. Both quotients use FULL centers. -/
def actualEquivNumericDerivedSection [IsSimpleGroup (P).Group]
    (hn : ¬IsMulCommutative (P).Group) :
    (P).Group ≃* (commutator (YGroup 4 3 2)) ⧸
      Subgroup.center (commutator (YGroup 4 3 2)) := by
  letI : Group.IsPerfect R432 := isPerfect_R432
  exact Fi23ActualPresentationToYQuotient.equiv.trans
    (CentralKernelDerivedFullCenterEquivalence.derivedFullCenterEquiv
      (quotMk F432Alt) (quotMk_surjective F432Alt) quotient_kernel_central
      (quotient_center_bot hn)).symm
end SymmetricSubgroupAsymptotics.Fi23ActualDerivedCenterComparison
