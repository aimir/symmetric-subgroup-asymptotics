import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CyclicSylowNormalizerOfInvolutionExclusion
import SymmetricSubgroupAsymptotics.GroupTheory.SimpleTwoGeneratorConjugateNormalClosure
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGGoodSylowOfTwoPSubgroups
import CFSG.Sporadic.Th.Max3.AllConjFinal
import CFSG.Sporadic.Th.KernelCentralizer
import CFSG.Sporadic.Th.KernelCentJ
import CFSG.Sporadic.Th.KernelSimple

/-! Actual Thompson's (2,3,19) pair supplies two conjugate19-subgroups.
Full involution centralizers exclude19, so actual Feit--Thompson proves
solubility of their Sylow normalizers. No old matrix model is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeThompsonGoodSylowNineteen
open CFSG.Sporadic.Th CFSGReduction
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : IsSimpleGroup J := Kernel.isSimpleGroup_J th_kernel_facts

 theorem excludes_full_involution_centralizers (t : J) (ht : orderOf t = 2) :
    ¬ 19 ∣ Nat.card (Subgroup.centralizer ({t} : Set J)) := by
  have hconj := Max3.all_involutions_conjugate t ht
  rw [← Kernel.card_centralizer_conj hconj,
    Kernel.centralizer_a_eq_M th_kernel_facts, Max3.card_M]
  norm_num

 theorem valuation_one : (Nat.card J).factorization 19 = 1 := by
  rw [Max3.natCard_J]
  have hp : Nat.Prime 19 := by decide
  have h1 : 1 ≤ Nat.factorization 90745943887872000 19 :=
    (hp.pow_dvd_iff_le_factorization (by decide)).mp (by norm_num)
  have h2 : ¬ 2 ≤ Nat.factorization 90745943887872000 19 := by
    intro h
    have hd : 19 ^ 2 ∣ 90745943887872000 :=
      (hp.pow_dvd_iff_le_factorization (by decide)).mpr h
    norm_num at hd
  omega

 theorem normalizer_soluble (P : Sylow 19 J) :
    Group.IsSolvable (Subgroup.normalizer (P : Set J)) :=
  CyclicSylowNormalizerOfInvolutionExclusion.sylow_normalizer_soluble P
    valuation_one excludes_full_involution_centralizers

private theorem product_pair_closure : Subgroup.closure ({a,a*b} : Set J) = ⊤ := by
  let R := Subgroup.closure ({a,a*b} : Set J)
  have ha : a ∈ R := Subgroup.subset_closure (Or.inl rfl)
  have hab : a*b ∈ R := Subgroup.subset_closure (Or.inr rfl)
  have hb : b ∈ R := by
    simpa only [inv_mul_cancel_left] using! R.mul_mem (R.inv_mem ha) hab
  apply top_unique
  rw [←closure_ab]
  apply (Subgroup.closure_le R).mpr
  rintro z (rfl|rfl)
  · exact ha
  · exact hb

 theorem seed_goodSylowPrime : GoodSylowPrime J 19 := by
  have ho : orderOf (a*b) = 19 := Kernel.orderOf_ab th_kernel_facts
  have hn : a*b ≠ 1 := by
    intro h
    rw [h,orderOf_one] at ho
    norm_num at ho
  have hU : IsPGroup 19 (Subgroup.zpowers (a*b)) := by
    apply IsPGroup.of_card (n := 1)
    rw [Nat.card_zpowers,ho,pow_one]
  have hV : IsPGroup 19 (Subgroup.zpowers (a*(a*b)*a⁻¹)) := by
    have hh := hU.map (MulAut.conj a).toMonoidHom
    rw [MonoidHom.map_zpowers] at hh
    exact hh
  have hg : Subgroup.zpowers (a*b) ⊔ Subgroup.zpowers (a*(a*b)*a⁻¹) = ⊤ :=
    SimpleTwoGeneratorConjugateNormalClosure.zpowers_sup_eq_top a (a*b)
      (by rw [pow_two]; exact Kernel.a_mul_a) hn product_pair_closure
  obtain ⟨P,_hP⟩ := hU.exists_le_sylow
  exact CFSGReduction.goodSylowPrime_of_two_p_subgroups_and_exists_soluble_normalizer
    _ _ hU hV hg ⟨P,normalizer_soluble P⟩

 theorem goodSylowPrime : GoodSylowPrime CFSG.Blueprint.NativeSporadic.Th 19 :=
  @CFSGReduction.goodSylowPrime_map J CFSG.Blueprint.NativeSporadic.Th
    (inferInstance : Group J) (inferInstance : Group CFSG.Blueprint.NativeSporadic.Th)
    (inferInstance : Finite J) thEquivJ.symm 19 seed_goodSylowPrime
end SymmetricSubgroupAsymptotics.NativeThompsonGoodSylowNineteen
