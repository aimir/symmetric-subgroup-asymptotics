import SymmetricSubgroupAsymptotics.Markers.LargeOrbitGeneratorConsequencesShapes
import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C1PrimitiveTail
import SymmetricSubgroupAsymptotics.GroupTheory.ChiefCompositionLength
import SymmetricSubgroupAsymptotics.GroupTheory.PermutationSectionNormalGenerators

/-! Ordinary generator bounds for the actual kernel supported on a primitive
head orbit.  Its image is normal in the actual primitive permutation image. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.LargeOrbitGeneratorConsequences
open MarkedC4

variable {X : Type} [Fintype X]

theorem genRank_le_groupRank (G : Type) [Group G] [Finite G] :
    genRank G ≤ Group.rank G := by
  obtain ⟨S, hcard, hgen⟩ := Group.rank_spec G
  exact (genRank_le hgen).trans_eq hcard

/-- The two small primitive degrees need no published input. -/
theorem smallPermutationNormal_genRank_bound
    (U : Subgroup (Equiv.Perm X)) (N : Subgroup U)
    (hr : Fintype.card X ≤ 3) : genRank N ≤ 3 := by
  have hinj : Function.Injective (fun n : N => ((n : U) : Equiv.Perm X)) := by
    intro a b hab
    exact Subtype.ext (Subtype.ext hab)
  have hc : Nat.card N ≤ 2 ^ 3 := by
    calc
      Nat.card N ≤ Nat.card (Equiv.Perm X) :=
        Nat.card_le_card_of_injective _ hinj
      _ = (Fintype.card X).factorial := by rw [Nat.card_perm, Nat.card_eq_fintype_card]
      _ ≤ (3 : ℕ).factorial := Nat.factorial_le hr
      _ ≤ 2 ^ 3 := by norm_num
  obtain ⟨S, hS, hpow⟩ := exists_generating_finset_two_pow_le N
  have hs : S.card ≤ 3 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hpow.trans hc)
  exact (genRank_le hS).trans hs

/-- The ordinary kernel rank adds to that of the actual image. -/
theorem genRank_le_kernel_add_range
    {G R : Type} [Group G] [Finite G] [Group R]
    (f : G →* R) : genRank G ≤ genRank f.ker + genRank f.range := by
  letI : Finite f.range :=
    Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  let e := QuotientGroup.quotientKerEquivRange f
  have hq : genRank (G ⧸ f.ker) ≤ genRank f.range :=
    genRank_le_of_surjective e.symm.toMonoidHom e.symm.surjective
  exact (genRank_le_of_normal f.ker).trans (Nat.add_le_add_left hq _)

end SymmetricSubgroupAsymptotics.LargeOrbitGeneratorConsequences
