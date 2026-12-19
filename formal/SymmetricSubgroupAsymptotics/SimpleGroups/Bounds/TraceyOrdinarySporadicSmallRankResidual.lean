module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.TraceyOrdinaryRetainedIndexResidual
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJ4Generation
public import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleOneFactorTripleOrdinaryTail

@[expose] public section

/-! The actual three-generator J4 presentation also pays the original
primitive coarse ordinary bound from degree32. Together with the twenty
proved sporadic pairs, only Tits and five sporadic tags remain above32.
Small original actions and block fibres remain explicit, and the same
retained numerical callback is used throughout. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.TraceyOrdinarySporadicSmallRankResidual
open PrimitiveSocleRawStructure TraceyStrictlySmallerTransitiveActions
open PrimitiveSocleLargeOneFactorOrdinaryCFSGReduction CFSGReduction

variable
    (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬ IsMulCommutative i.Model → RemainingSufficientSimpleIndexAfterReeFFourOuter i →
        ModelBoundsAfterReeFFourIndexSquare i)

include remaining in
theorem j4_genRank_le_ceiling
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    (D : NonaffineData G X) (hk : D.factorCount = 1)
    (e : D.Simple ≃* (CFSG.Index.sporadic .j4).Model) (hn : 32 ≤ Nat.card X) :
    MarkedC4.genRank G ≤ traceyPermutationGeneratorCeiling (Nat.card X) := by
  letI : Finite (CFSG.Index.sporadic .j4).Model := Finite.of_equiv D.Simple e.toEquiv
  letI : IsSimpleGroup (CFSG.Index.sporadic .j4).Model := e.symm.isSimpleGroup
  have hni : ¬ IsMulCommutative (CFSG.Index.sporadic .j4).Model := by
    intro hc
    exact D.noncommutative ((isMulCommutative_congr e).mpr hc)
  have hp : ModelSufficientSimpleIndexBounds (.sporadic .j4) :=
    remaining (.sporadic .j4) hni (by trivial)
  obtain ⟨ell,hell⟩ := exists_leastProperIndex D.Simple
  have hout := (sufficientSimpleIndexBounds_of_mulEquiv e hp ell hell).2
  have hsimple : MarkedC4.genRank D.Simple ≤ 3 := by
    let e0 : D.Simple ≃* CFSG.Models.Presentations.J4.Model := e
    letI : Finite CFSG.Models.Presentations.J4.Model := Finite.of_equiv D.Simple e0.toEquiv
    rw [CoprimeNilpotentProductGenerators.genRank_mulEquiv e0]
    obtain ⟨S,hS,hcard⟩ := CFSGGeneration.j4_three_generators
    exact (MarkedC4.genRank_le hS).trans hcard
  exact PrimitiveSocleOneFactorTripleOrdinaryTail.genRank_le_ceiling
    D hk hsimple ell hell hout hn

variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))
    [MulAction.IsPretransitive J (Fin n)]

end SymmetricSubgroupAsymptotics.TraceyOrdinarySporadicSmallRankResidual
