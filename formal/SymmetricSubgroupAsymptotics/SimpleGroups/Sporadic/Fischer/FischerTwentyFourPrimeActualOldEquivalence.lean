import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMThreeAFi24
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.PerfectSmallNormalCenter
import SymmetricSubgroupAsymptotics.SimpleGroups.OldYNumericRelabel
import SymmetricSubgroupAsymptotics.GroupTheory.DerivedCenterSandwichEquivalence

/-! Exact closed native/TauCeti Fi24prime to the original historical Y442
derived FULL-center quotient. Only proved actual yJ, surjectivity, perfectness,
and kernel bound are used; no old simplicity, order, or recognition premise. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.FischerTwentyFourPrimeActualOldEquivalence
open CFSG.YGroups CFSG.HardMathSupport.Dickson.I271.TabMThreeA
open CFSG.Sporadic.Fi24
abbrev D := ↥(commutator (YGroup 4 4 2))
local instance : Group.IsPerfect D :=
  Subgroup.isPerfect_iff.2 y442_commutator_commutator

theorem kernel_central : yJ.ker ≤ Subgroup.center D := by
  letI : Finite yJ.ker := card_ker_yJ_le.1
  exact PerfectSmallNormalCenter.normal_card_le_three yJ.ker card_ker_yJ_le.2

private theorem noncommute_of_orders_two_three_twentyNine
    {G : Type*} [Group G] (x y : G) (hx : x ^ 2 = 1) (hy : y ^ 3 = 1)
    (hxy : orderOf (x * y) = 29) : x * y ≠ y * x := by
  intro h
  have hx6 : x ^ 6 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hx, one_pow]
  have hy6 : y ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hy, one_pow]
  have hp : (x * y) ^ 6 = 1 := by
    rw [Commute.mul_pow h 6, hx6, hy6, one_mul]
  have hd : 29 ∣ 6 := by
    rw [← hxy]
    exact orderOf_dvd_of_pow_eq_one hp
  norm_num at hd

private theorem generators_not_commute : a * b ≠ b * a :=
  noncommute_of_orders_two_three_twentyNine a b a_sq b_cube orderOf_ab

theorem target_center_bot : Subgroup.center J = ⊥ := by
  letI : IsSimpleGroup J := isSimpleGroup_J
  rcases (inferInstance : (Subgroup.center J).Normal).eq_bot_or_eq_top with h | h
  · exact h
  · exfalso
    have ha : a ∈ Subgroup.center J := h ▸ Subgroup.mem_top a
    exact generators_not_commute (Subgroup.mem_center_iff.1 ha b).symm

noncomputable def nativeToOld : CFSG.Blueprint.NativeSporadic.Fi24prime ≃*
    CFSG.Models.Fischer24Prime :=
  fi24EquivJ.trans
    ((CentralKernelDerivedFullCenterEquivalence.quotientFullCenterEquiv yJ yJ_surjective
      kernel_central target_center_bot).symm.trans
        (DerivedCenterSandwichEquivalence.congr OldY442NumericRelabel.equiv))

noncomputable def actualEquivOld : TauCeti.SporadicName.Fi24Prime.Group ≃*
    CFSG.Models.Fischer24Prime :=
  (Classical.choice CFSG.Sporadic.Bridge.Fi24.nonempty_mulEquiv).symm.trans nativeToOld
end SymmetricSubgroupAsymptotics.FischerTwentyFourPrimeActualOldEquivalence
