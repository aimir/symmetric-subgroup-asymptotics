module

public import SymmetricSubgroupAsymptotics.GroupTheory.ActualRawMonsterOneFactorOrdinary
public import SymmetricSubgroupAsymptotics.Primitive.PrimitiveElevenHeadTrivialOuterOrdinary

@[expose] public section

/-! ALL multiplicities of the actual raw Y443 simple factor. Only genuine
upstream outer triviality and already proved literal raw generation/small-action
facts are used. No old Y555 identification, source order, numerical model
callback, global old classification or smaller-action hypothesis occurs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.ActualRawMonsterPrimitiveOrdinary
open PrimitiveSocleRawStructure CFSGReduction
open ActualRawMonsterOneFactorOrdinary

variable {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    [FaithfulSMul G X] [Nontrivial X] [MulAction.IsPreprimitive G X]
    (D : NonaffineData G X)

theorem genRank_le_ceiling (e : D.Simple ≃* Raw.Derived) :
    MarkedC4.genRank G ≤ traceyPermutationGeneratorCeiling (Nat.card X) := by
  letI : Finite Raw.Derived := Finite.of_equiv D.Simple e.toEquiv
  letI : IsSimpleGroup Raw.Derived := e.symm.isSimpleGroup
  have hnon : ¬IsMulCommutative Raw.Derived :=
    fun hc => D.noncommutative ((isMulCommutative_congr e).mpr hc)
  have houter : Nat.card (Outer D.Simple)=1 := by
    rw [outer_card_congr e]
    exact raw_outer_card_eq_one
  have hhead := CFSGAxiomMonsterY443FiniteBudgets.sameD_simple_rank_le_eleven D e
  obtain ⟨ell,hell⟩ := exists_leastProperIndex D.Simple
  have hlarge : 27 ≤ ell :=
    CFSGAxiomMonsterY443SmallAction.least_index_ge_twentySeven hnon ell
      (leastProperIndex_of_mulEquiv e ell hell)
  exact PrimitiveElevenHeadTrivialOuterOrdinary.genRank_le_ceiling D hhead houter ell hell hlarge

end SymmetricSubgroupAsymptotics.ActualRawMonsterPrimitiveOrdinary
