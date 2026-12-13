import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.Fi22ActualCentralExtensionFields
import CFSG.Sporadic.Fi22.Simple
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.CentralExtensionDerivedCenterTransport
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.CentralKernelDerivedFullCenterEquivalence
import SymmetricSubgroupAsymptotics.GroupTheory.DerivedCenterSandwichEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.OldYNumericRelabel

/-! The actual Y332 -> R332 -> nativeFi22 central-extension chain identifies
FULL derived-center quotients. No old model simplicity/finiteness/cardinality
or recognition assumption occurs in either exported equivalence. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Fi22OldNativeFromCentralFields
open CFSG.YGroups CFSG.Sporadic.Recognition.YCover
open CFSG.Sporadic.Recognition.Fi22Multiplier
open SymmetricSubgroupAsymptotics.Fi22ActualCentralExtensionFields
abbrev S := CFSG.Blueprint.NativeSporadic.Fi22

theorem first_kernel_central : (quotMk F332).ker ≤ Subgroup.center (YGroup 3 3 2) := by
  change (QuotientGroup.mk' (Subgroup.normalClosure {F332})).ker ≤ _
  rw [QuotientGroup.ker_mk']
  apply Subgroup.normalClosure_le_normal
  exact Set.singleton_subset_iff.2 F332_mem_center

theorem target_center_bot : Subgroup.center S = ⊥ := by
  letI : IsSimpleGroup S := CFSG.Sporadic.Fi22.isSimpleGroup_Fi22
  rcases (inferInstance : (Subgroup.center S).Normal).eq_bot_or_eq_top with h | h
  · exact h
  · exfalso
    have hc := Subgroup.center_eq_top_iff.mp h
    letI : CommGroup S := { (inferInstance : Group S) with mul_comm := hc.is_comm.comm }
    have hp := IsSimpleGroup.prime_card (α := S)
    rw [CFSG.Sporadic.Fi22.card_Fi22] at hp
    norm_num at hp

/-- Generic in the target `T`. Stated for the native group `S`, the instance unification
reaches the maximum recursion depth; the instance is passed explicitly in
`numericDerivedCenterToNative`, as in `HSFiveOriginalNormalizerInstallation.of_native`. -/
noncomputable def derivedCenterToOf {T : Type*} [Group T] (rho : R332 →* T)
    (hs : Function.Surjective rho) (hk : rho.ker ≤ Subgroup.center R332)
    (hc : Subgroup.center T = ⊥) :
    (commutator (YGroup 3 3 2)) ⧸ Subgroup.center (commutator (YGroup 3 3 2)) ≃* T := by
  letI : Group.IsPerfect R332 := isPerfect_R332
  exact (CentralExtensionDerivedCenterTransport.derivedCenterEquiv
    (quotMk F332) (quotMk_surjective F332) first_kernel_central).trans
      (CentralKernelDerivedFullCenterEquivalence.quotientFullCenterEquiv rho hs hk hc)

noncomputable def numericDerivedCenterToNative :
    (commutator (YGroup 3 3 2)) ⧸ Subgroup.center (commutator (YGroup 3 3 2)) ≃* S :=
  @derivedCenterToOf S Units.instGroup rhoFi22 rhoFi22_surjective ker_rhoFi22_le_center
    target_center_bot

noncomputable def nativeToOld : S ≃* CFSG.Models.Fischer22 :=
  numericDerivedCenterToNative.symm.trans
    (DerivedCenterSandwichEquivalence.congr OldY332NumericRelabel.equiv)

end SymmetricSubgroupAsymptotics.Fi22OldNativeFromCentralFields
