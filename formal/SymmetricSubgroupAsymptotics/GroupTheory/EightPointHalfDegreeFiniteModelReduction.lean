import SymmetricSubgroupAsymptotics.Primitive.PrimitiveBoundedSharpCFSGReduction
import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleEightPointTitsExclusion
import SymmetricSubgroupAsymptotics.GroupTheory.IntransitiveOrdinaryGeneratorInduction
import SymmetricSubgroupAsymptotics.Binary.BinaryBlockOrdinaryGeneratorInduction
import SymmetricSubgroupAsymptotics.Nonbinary.Ternary.TernaryBlockOrdinaryGeneratorInduction
import SymmetricSubgroupAsymptotics.GroupTheory.FourPointBlockOrdinaryGeneratorInduction
import SymmetricSubgroupAsymptotics.GroupTheory.PermutationSmallDegreeOrdinaryGenerators
import Mathlib.Data.Nat.Find

/-! Bounded ordinary half-degree induction on ACTUAL actions through
8, with the full S3 exception. Every failed action yields a least-degree
failed primitive action with an actual sporadic socle factor. Tits is
excluded by its proved original order lower bound. The minimal witness
is a global smaller action: it is NOT asserted to be a subquotient of the
original input group. No new finite-model generator hypothesis is used,
and the sporadic disjunction is not an unconditional eight-point bound. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.EightPointHalfDegreeFiniteModelReduction
open PrimitiveSocleRawStructure PermutationOrdinarySmallerActions
open PrimitiveSocleLargeOneFactorOrdinaryCFSGReduction

/-- Exact actual failed action and its induction minimality. The group
is not claimed to be a subquotient of a preceding input group. -/
structure PrimitiveSporadicCounterexample (bound : ℕ) where
  degree : ℕ
  degree_ge_four : 4 ≤ degree
  degree_le : degree ≤ bound
  group : Subgroup (Equiv.Perm (Fin degree))
  transitive : MulAction.IsPretransitive group (Fin degree)
  primitive : MulAction.IsPreprimitive group (Fin degree)
  failed : degree < 2*MarkedC4.genRank group
  minimal : ∀ k : ℕ, k < degree → ∀ L : Subgroup (Equiv.Perm (Fin k)),
    (k = 3 → L ≠ ⊤) → 2*MarkedC4.genRank L ≤ k
  socle : NonaffineData group (Fin degree)
  sporadic : CFSG.Sporadic
  equiv : socle.Simple ≃* sporadic.Model

private theorem half_degree_of_imprimitive_small (n : ℕ) (hn : 4 ≤ n) (hsmall : n ≤ 8)
    (J : Subgroup (Equiv.Perm (Fin n))) (ht : MulAction.IsPretransitive J (Fin n))
    (hp : ¬ MulAction.IsPreprimitive J (Fin n))
    (hbelow : ∀ k : ℕ, k < n → ∀ L : Subgroup (Equiv.Perm (Fin k)),
      (k = 3 → L ≠ ⊤) → ∃ S : Finset L, Subgroup.closure (S : Set L) = ⊤ ∧ 2*S.card ≤ k) :
    2*MarkedC4.genRank J ≤ n := by
  letI : MulAction.IsPretransitive J (Fin n) := ht
  letI : Nontrivial (Fin n) := Finite.one_lt_card_iff_nontrivial.mp
    (by simpa only [Nat.card_fin] using! (show 1 < n by omega))
  let x : Fin n := ⟨0,by omega⟩
  obtain ⟨block⟩ := originalMinimalBlock_nonempty (A := J) x hp
  letI : Fintype block.Points := Fintype.ofFinite _
  have hprod := block.degree_product
  simp only [Nat.card_fin] at hprod
  obtain ⟨hr,htop⟩ := block.degrees_ge_two
  have hr4 : Nat.card block.Fibre ≤ 4 := by nlinarith only [hprod,htop,hsmall]
  have hcases : Nat.card block.Fibre = 2 ∨ Nat.card block.Fibre = 3 ∨
      Nat.card block.Fibre = 4 := by omega
  have hrel : Nat.card block.Fibre = (MulAction.stabilizer J x).relIndex block.subgroup :=
    originalTransitiveBlockFibre_card x block.subgroup block.covers.le
  rcases hcases with h2 | h3 | h4
  · let pair : TransitiveBinaryPairCover J x :=
      ⟨block.subgroup,block.covers,hrel.symm.trans h2⟩
    obtain ⟨S,hgen,hcard⟩ := BinaryBlockOrdinaryGeneratorInduction.subgroup_half_degree_generators
      n J ht x pair block.proper hbelow
    exact (Nat.mul_le_mul_left 2 (MarkedC4.genRank_le hgen)).trans hcard
  · obtain ⟨S,hgen,hcard⟩ := TernaryBlockOrdinaryGeneratorInduction.subgroup_half_degree_generators
      n J ht x block.subgroup block.covers.le block.proper (hrel.symm.trans h3) hbelow
    exact (Nat.mul_le_mul_left 2 (MarkedC4.genRank_le hgen)).trans hcard
  · obtain ⟨S,hgen,hcard⟩ := FourPointBlockOrdinaryGeneratorInduction.subgroup_half_degree_generators
      n J x block h4 hbelow
    exact (Nat.mul_le_mul_left 2 (MarkedC4.genRank_le hgen)).trans hcard

end SymmetricSubgroupAsymptotics.EightPointHalfDegreeFiniteModelReduction
