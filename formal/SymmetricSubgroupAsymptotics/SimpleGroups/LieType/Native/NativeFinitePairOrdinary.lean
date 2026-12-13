module

public import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleBoundedMultiplePairOrdinary
public import SymmetricSubgroupAsymptotics.Primitive.OriginalNonaffineSmallPairBlockOrdinaryStep

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeFinitePairOrdinary
open PrimitiveSocleRawStructure CFSGReduction TraceyStrictlySmallerTransitiveActions
section Primitive
variable {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    [FaithfulSMul G X] [Nontrivial X] [MulAction.IsPreprimitive G X]
    (D : NonaffineData G X)

theorem primitive_from_pair {M : Type} [Group M]
    (e : D.Simple ≃* M) (hpair : CFSGGeneration.TwoGenerated M)
    (hpacket : ∀ ell : ℕ, LeastProperIndex M ell →
      ell^2 < Nat.card M ∧ SufficientOuterOrderBudget ell (Nat.card (Outer M)))
    (hbelow : SmallerTransitiveRankBound (Nat.card X)) :
    MarkedC4.genRank G ≤ traceyPermutationGeneratorCeiling (Nat.card X) := by
  letI : Finite M := Finite.of_equiv D.Simple e.toEquiv
  by_cases hk : D.factorCount = 1
  · exact PrimitiveSocleSufficientPairAllDegreeOrdinary.genRank_le_ceiling D hk e hpair
      (fun ell hell => (hpacket ell hell).2)
  · obtain ⟨ell, hell⟩ := exists_leastProperIndex D.Simple
    have hp := CFSGReduction.sufficientSimpleIndexBounds_of_mulEquiv e hpacket ell hell
    have hs : MarkedC4.genRank D.Simple ≤ 2 := by
      rw [CoprimeNilpotentProductGenerators.genRank_mulEquiv e]
      obtain ⟨S,hS,hcard⟩ := hpair
      exact (MarkedC4.genRank_le hS).trans hcard
    exact PrimitiveSocleBoundedMultiplePairOrdinary.genRank_le_ceiling D ell hbelow hell
      (by have hh := D.factorCount_pos; omega) hp.1 hp.2 hs

end Primitive
section Block
variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))
    [MulAction.IsPretransitive J (Fin n)] {x₀ : Fin n}
    (block : OriginalMinimalBlock (A := J) x₀) [Fintype block.Points]
    (D : NonaffineData block.Component block.Fibre)

theorem block_from_pair {M : Type} [Group M]
    (e : D.Simple ≃* M) (hpair : CFSGGeneration.TwoGenerated M)
    (hpacket : ∀ ell : ℕ, LeastProperIndex M ell →
      ell^2 < Nat.card M ∧ SufficientOuterOrderBudget ell (Nat.card (Outer M)))
    (hmin : ∀ ell : ℕ, LeastProperIndex M ell → 13 ≤ ell)
    (i : block.Points) (hbelow : SmallerTransitiveRankBound n) :
    MarkedC4.genRank J ≤ traceyPermutationGeneratorCeiling n := by
  by_cases hr : 25 ≤ Nat.card block.Fibre
  · exact OriginalNonaffineDisplayedPairBlockOrdinaryStep.genRank_le_ceiling_of_model
      J block D e hpair hpacket i hr hbelow
  · classical
    obtain ⟨S,hS,hcard⟩ := hpair
    let U := S.image e.symm
    have hU : Subgroup.closure (U : Set D.Simple)=⊤ := by
      rw [Finset.coe_image]
      change Subgroup.closure (e.symm.toMonoidHom '' (S : Set M))=⊤
      rw [← MonoidHom.map_closure,hS]
      exact Subgroup.map_top_of_surjective e.symm.toMonoidHom e.symm.surjective
    have hUc : U.card ≤ 2 := Finset.card_image_le.trans hcard
    obtain ⟨ell,hell⟩ := exists_leastProperIndex D.Simple
    have hactual := CFSGReduction.sufficientSimpleIndexBounds_of_mulEquiv e hpacket ell hell
    have h13 := (hmin ell (CFSGReduction.leastProperIndex_of_mulEquiv e ell hell)).trans
      (PrimitiveSocleLeastIndexDegreeComparison.least_index_le_degree D ell hell)
    exact OriginalNonaffineSmallPairBlockOrdinaryStep.genRank_le_ceiling_of_degree_band
      J block D i (by omega) (by omega) U hU hUc hbelow ell hell hactual.1 hactual.2

end Block
end SymmetricSubgroupAsymptotics.NativeFinitePairOrdinary
