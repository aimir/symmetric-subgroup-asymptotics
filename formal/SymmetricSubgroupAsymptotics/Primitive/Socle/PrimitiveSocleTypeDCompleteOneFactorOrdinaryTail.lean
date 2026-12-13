module

public import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleModelPairOrdinaryTail
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDGenerationModels
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDProperIndexOrderBudget
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGClassicalSufficientSimpleIndexReduction

@[expose] public section

/-! All original type-D ranks in the one-factor ordinary tail. The same
actual model supplies its proved generating pair and local outer budget.
Rank four consumes the already proved sufficient triality outer budget;
higher ranks consume the proved sharp outer bound. No group-classification
catalogue, global generation input, or scalar-fitting hypothesis is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.PrimitiveSocleTypeDCompleteOneFactorOrdinaryTail
open PrimitiveSocleRawStructure

variable {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    (D : NonaffineData G X)

theorem genRank_le_ceiling (hk : D.factorCount = 1)
    (r : ℕ) (hr : 4 ≤ r) (q : CFSG.PrimePower)
    (e : D.Simple ≃* CFSG.Models.D r q) (hn : 32 ≤ Nat.card X) :
    MarkedC4.genRank G ≤ traceyPermutationGeneratorCeiling (Nat.card X) := by
  letI : IsSimpleGroup (CFSG.Models.D r q) := e.symm.isSimpleGroup
  letI : Finite (CFSG.Models.D r q) := Finite.of_equiv D.Simple e.toEquiv
  have houter : ∀ ell : ℕ, LeastProperIndex (CFSG.Models.D r q) ell →
      SufficientOuterOrderBudget ell (Nat.card (Outer (CFSG.Models.D r q))) := by
    intro ell hell
    by_cases hfour : r = 4
    · subst r
      exact (CFSGReduction.typeD_four_sufficientSimpleIndexBudget q ell hell).2
    · have hellT := CFSGReduction.leastProperIndex_of_mulEquiv e.symm ell hell
      have hell5 : 5 ≤ ell := nonabelianSimple_leastProperIndex_five_le
        (fun h => D.noncommutative (isMulCommutative_iff.mpr h)) hellT.1
      exact SufficientOuterOrderBudget.of_sharp hell5
        (CFSGReduction.typeD_high_outer_card_le_log r (by omega) q ell hell)
  exact PrimitiveSocleModelPairOrdinaryTail.genRank_le_ceiling_of_outer_budget
    D hk e (CFSGReduction.typeD_twoGenerated_of_index r q hr) houter hn

theorem exists_generating_finset (hk : D.factorCount = 1)
    (r : ℕ) (hr : 4 ≤ r) (q : CFSG.PrimePower)
    (e : D.Simple ≃* CFSG.Models.D r q) (hn : 32 ≤ Nat.card X) :
    ∃ U : Finset G, Subgroup.closure (U : Set G) = ⊤ ∧
      U.card ≤ traceyPermutationGeneratorCeiling (Nat.card X) := by
  obtain ⟨U,hU,hgen⟩ := MarkedC4.genRank_spec (G := G)
  exact ⟨U,hgen,hU.le.trans (genRank_le_ceiling D hk r hr q e hn)⟩

end SymmetricSubgroupAsymptotics.PrimitiveSocleTypeDCompleteOneFactorOrdinaryTail
