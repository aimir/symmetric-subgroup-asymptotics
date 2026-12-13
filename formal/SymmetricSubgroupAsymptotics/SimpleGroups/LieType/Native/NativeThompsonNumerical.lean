module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.FinitePermutationSmallOuterIndexPacket
public import SymmetricSubgroupAsymptotics.SimpleGroups.PrimePeriodSimpleQuotientIndex
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGSimpleIndexTransport
public import CFSG.Sporadic.ThSchreier.NodeFullAutomorphism
public import CFSG.Sporadic.Th.KernelSimple

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.NativeThompsonNumerical
open CFSG.Sporadic.Th CFSG.Sporadic.ThSchreier PrimitiveSocleRawStructure
abbrev M := CFSG.Blueprint.NativeSporadic.Th
local instance : Finite M := Nat.finite_of_card_ne_zero (by rw [card_nativeTh_kernel]; norm_num)
local instance : IsSimpleGroup M := Kernel.isSimpleGroup_Th th_kernel_facts

 theorem faithful_source_action : FaithfulSMul J planeX := Kernel.faithful_planeX th_kernel_facts
 theorem faithful_source_degree : Nat.card planeX = 143127000 := by
  rw [Nat.card_coe_set_eq,Kernel.ncard_planeX th_kernel_facts]

 theorem seed_least_index_le (ell : ℕ) (hell : LeastProperIndex J ell) : ell ≤ 143127000 := by
  have hm := Subgroup.card_mul_index H
  rw [Kernel.card_H th_kernel_facts,Max3.natCard_J] at hm
  have hi : H.index = 143127000 := by omega
  have hn : H ≠ ⊤ := by
    intro he
    simp only [he,Subgroup.index_top] at hi
    norm_num at hi
  exact (hell.2 H hn).trans_eq hi

 theorem outer_seed_card_eq_one : Nat.card (Outer J) = 1 := by
  have h := CFSG.Sporadic.ThSchreier.subsingleton_outer_of_inner
    CFSG.Sporadic.ThSchreier.inner_J
  exact Nat.card_eq_one_iff_unique.2 ⟨h,inferInstance⟩

 theorem seed_sufficient_index (ell : ℕ) (hell : LeastProperIndex J ell) :
    ell^2 < Nat.card J ∧ SufficientOuterOrderBudget ell (Nat.card (Outer J)) := by
  have hu := seed_least_index_le ell hell
  have hs : (143127000 : ℕ)^2 < Nat.card J := by rw [Max3.natCard_J]; norm_num
  obtain ⟨K,hK,he⟩ := hell.1
  have hl : 2 ≤ ell := by have := K.one_lt_index_of_ne_top hK; omega
  exact ⟨(Nat.pow_le_pow_left hu 2).trans_lt hs,
    FinitePermutationSmallOuterIndexPacket.outer_budget_of_le_two hl
      (by rw [outer_seed_card_eq_one]; decide)⟩

 theorem sufficient_index (ell : ℕ) (hell : LeastProperIndex M ell) :
    ell^2 < Nat.card M ∧ SufficientOuterOrderBudget ell (Nat.card (Outer M)) :=
  by
    have hp := seed_sufficient_index ell
      (@CFSGReduction.leastProperIndex_of_mulEquiv M J
        (inferInstance : Group M) (inferInstance : Group J) thEquivJ ell hell)
    simpa only [Nat.card_congr thEquivJ.toEquiv,@CFSGReduction.outer_card_congr M J
      (inferInstance : Group M) (inferInstance : Group J) thEquivJ] using! hp

 theorem least_index_ge_thirtyOne (ell : ℕ) (hell : LeastProperIndex M ell) : 31 ≤ ell := by
  have hd : 31 ∣ Nat.card M := by rw [card_nativeTh_kernel]; decide
  obtain ⟨K,hK,he⟩ := hell.1
  simpa only [he] using! PrimePeriodSimpleQuotientIndex.prime_le_proper_index
    31 (by decide) hd K hK
end SymmetricSubgroupAsymptotics.NativeThompsonNumerical
