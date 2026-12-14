import SymmetricSubgroupAsymptotics.Assembly.ActualRawMonsterPrimitiveOrdinary
import SymmetricSubgroupAsymptotics.Assembly.OriginalElevenHeadTrivialOuterOrdinaryStep

/-! The actual raw Y443 branch of original minimal-block induction. No
old Monster identification or source order is used; all local facts are
supplied by genuine upstream outer triviality and checked raw generation
and small-action exclusion. Strict induction is only on the actual top. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.OriginalRawMonsterOrdinaryStep
open PrimitiveSocleRawStructure CFSGReduction TraceyStrictlySmallerTransitiveActions
open ActualRawMonsterOneFactorOrdinary

variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))
    [MulAction.IsPretransitive J (Fin n)] {x₀ : Fin n}
    (block : OriginalMinimalBlock (A := J) x₀) [Fintype block.Points]
    (D : NonaffineData block.Component block.Fibre)

theorem genRank_le_ceiling (e : D.Simple ≃* Raw.Derived)
    (i : block.Points) (hbelow : SmallerTransitiveRankBound n) :
    MarkedC4.genRank J ≤ traceyPermutationGeneratorCeiling n := by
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
  exact OriginalElevenHeadTrivialOuterOrdinaryStep.genRank_le_ceiling
    J block D i hhead houter ell hell hlarge hbelow

end SymmetricSubgroupAsymptotics.OriginalRawMonsterOrdinaryStep
