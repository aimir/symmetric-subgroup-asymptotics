module

public import CFSG.Sporadic.Bridge.Y443Relabel
public import CFSG.RankThree.PartOne.SPOR.OuterM
public import SymmetricSubgroupAsymptotics.GroupTheory.DerivedCenterSandwichEquivalence
public import SymmetricSubgroupAsymptotics.Assembly.CFSGAxiomMonsterY443FiniteBudgets
public import SymmetricSubgroupAsymptotics.Assembly.CFSGAxiomMonsterY443SmallAction
public import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleOneFactorOrdinaryRecurrence
public import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.TraceyCoarseCeilingMonotonicity

@[expose] public section

/-! The actual raw Y443 Monster branch of the extended classifier pays
the one-factor coarse ordinary bound, without the old Y555 model, an old
CFSG classification assumption, an outer-budget callback, or an order
formula. The literal raw port is the explicitly selected target of
CFSGCatalogueWithAxiomMonster; its bridge below is to the genuine upstream
carrier. Upstream group definitions and theorems are imported unchanged.

This file is legacy syntax because it consumes legacy SSA generic proofs
alongside actual new-module CFSG imports. No upstream module is modified. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.ActualRawMonsterOneFactorOrdinary
open PrimitiveSocleRawStructure CFSGReduction
namespace Raw
abbrev Group := CFSGAxiomMonsterY443ElevenGenerators.MonsterY443
abbrev Derived := CFSGAxiomMonsterY443ElevenGenerators.MonsterY443Derived
end Raw

/-- Literal equality of defining source bodies, not a recognition theorem. -/
def openRawEquiv : CFSG.Open.MonsterY443 ≃* Raw.Group := by
  change PresentedGroup
      CFSGAxiomMonsterY443ElevenGenerators.monsterY443Rels ≃*
    PresentedGroup CFSGAxiomMonsterY443ElevenGenerators.monsterY443Rels
  exact MulEquiv.refl _

/-- The actual native Fin12 presentation is relabelled by the proved
upstream equivalence, followed only by the literal defining-body view. -/
def nativeRawEquiv : CFSG.Blueprint.NativeSporadic.M ≃* Raw.Derived :=
  CFSG.Sporadic.Bridge.Y443.commutatorMulEquiv.trans
    (DerivedCenterSandwichEquivalence.derivedEquiv openRawEquiv)

theorem raw_outer_card_eq_one [IsSimpleGroup Raw.Derived] :
    Nat.card (Outer Raw.Derived) = 1 :=
  CFSG.RankThree.PartOne.SPOR.card_outer_M_of_simple nativeRawEquiv.symm

theorem eleven_le_coarse_ceiling (n : ℕ) (hn : 27 ≤ n) :
    11 ≤ traceyPermutationGeneratorCeiling n := by
  have h27 : 11 ≤ traceyPermutationGeneratorCeiling 27 :=
    IntegerLogSquareRootCeilingCertificate.le_ceil_of_square 27 1 5 11
      (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h27.trans (TraceyCoarseCeilingMonotonicity.ceiling_mono (by decide) hn)

variable {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    (D : NonaffineData G X)

theorem genRank_le_eleven (hk : D.factorCount = 1)
    (e : D.Simple ≃* Raw.Derived) : MarkedC4.genRank G ≤ 11 := by
  letI : IsSimpleGroup Raw.Derived := e.symm.isSimpleGroup
  have ho : Nat.card (Outer D.Simple) = 1 := by
    rw [outer_card_congr e]
    exact raw_outer_card_eq_one
  have hs := CFSGAxiomMonsterY443FiniteBudgets.sameD_simple_rank_le_eleven D e
  have h := PrimitiveSocleOneFactorOrdinaryRecurrence.genRank_le_simple_add_outer_multiplicity D hk
  rw [ho, ArithmeticFunction.cardFactors_one, add_zero] at h
  exact h.trans hs

theorem genRank_le_ceiling (hk : D.factorCount = 1)
    (e : D.Simple ≃* Raw.Derived) :
    MarkedC4.genRank G ≤ traceyPermutationGeneratorCeiling (Nat.card X) := by
  have hn := CFSGAxiomMonsterY443SmallAction.degree_ge_twentySeven D e
  exact (genRank_le_eleven D hk e).trans (eleven_le_coarse_ceiling _ hn)

end SymmetricSubgroupAsymptotics.ActualRawMonsterOneFactorOrdinary
