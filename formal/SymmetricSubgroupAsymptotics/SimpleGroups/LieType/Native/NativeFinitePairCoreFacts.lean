import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeRuBinaryGoodSylow
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeThompsonGoodSylowNineteen
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGTwoGenerationBasic
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGGoodSylowPrime

/-! Only the actual pair proofs and an elementary normalizer consequence.
No primitive polylog tools or semisimple routing theorem is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeFinitePairCoreFacts
open CFSGReduction CFSG.Sporadic.SmallF2

theorem ru_pair : CFSGGeneration.TwoGenerated CFSG.Blueprint.NativeSporadic.Ru :=
  @CFSGGeneration.of_mulEquiv NativeRuBinaryGoodSylow.Seed
    (inferInstance : Group NativeRuBinaryGoodSylow.Seed) CFSG.Blueprint.NativeSporadic.Ru
    (inferInstance : Group CFSG.Blueprint.NativeSporadic.Ru)
    NativeRuBinaryGoodSylow.nativeEquivSeed.symm
    (CFSGGeneration.closure_pair (gA NativeRuBinaryGoodSylow.D) (gB NativeRuBinaryGoodSylow.D))

theorem th_pair : CFSGGeneration.TwoGenerated CFSG.Blueprint.NativeSporadic.Th :=
  @CFSGGeneration.of_mulEquiv CFSG.Sporadic.Th.J
    (inferInstance : Group CFSG.Sporadic.Th.J) CFSG.Blueprint.NativeSporadic.Th
    (inferInstance : Group CFSG.Blueprint.NativeSporadic.Th)
    CFSG.Sporadic.Th.thEquivJ.symm
    (CFSGGeneration.closure_pair CFSG.Sporadic.Th.gA CFSG.Sporadic.Th.gB)

theorem soluble_plus_one_of_goodSylow {G : Type*} [Group G]
    (h : ∃ p, GoodSylowPrime G p) : ∃ (N : Subgroup G) (g : G), Group.IsSolvable N ∧
      Subgroup.closure (({g} : Set G) ∪ N) = ⊤ := by
  obtain ⟨p,_hp,P,g,hsol,hgen⟩ := h
  let N := Subgroup.normalizer (P : Set G)
  have hNgen : Subgroup.closure ((N : Set G) ∪ N.map (MulAut.conj g).toMonoidHom) = ⊤ := by
    apply top_unique
    rw [←hgen]
    apply Subgroup.closure_mono
    exact Set.union_subset_union Subgroup.le_normalizer
      (Subgroup.map_mono Subgroup.le_normalizer)
  exact ⟨N,g,hsol,one_extra_generator_of_two_conjugates N g hNgen⟩
end SymmetricSubgroupAsymptotics.NativeFinitePairCoreFacts
