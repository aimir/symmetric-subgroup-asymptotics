import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGCatalogueWithNativeGTwoFFourData
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeFinitePairModelPayload
import SymmetricSubgroupAsymptotics.Assembly.OldNonMonsterOriginalOrdinaryStep
import SymmetricSubgroupAsymptotics.Assembly.OriginalNativeGTwoFFourOrdinaryStep
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.TraceyOrdinaryGlobalFiniteModelCounterexample

/-! The imprimitive case of `NativeExtendedCatalogueTraceyOrdinary`, and its minimal counterexample argument with the induction step as a
hypothesis. The Monster branch is the argument `monster : MonsterStep`. Its proof, `OriginalRawMonsterOrdinaryStep.genRank_le_ceiling`,
needs 6 GB of imports that the other branches do not; the final assembly supplies it, so that this module stays below the 16 GiB limit. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueTraceyImprimitive
open PrimitiveSocleRawStructure CFSGReduction TraceyStrictlySmallerTransitiveActions

/-- The bound for imprimitive actions whose block component has the Monster as socle factor.
Proved by `OriginalRawMonsterOrdinaryStep.genRank_le_ceiling`. -/
def MonsterStep : Prop :=
  ∀ {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n))) [MulAction.IsPretransitive J (Fin n)] {x₀ : Fin n}
    (block : OriginalMinimalBlock (A := J) x₀) [Fintype block.Points]
    (D : NonaffineData block.Component block.Fibre) (u),
    (D.Simple ≃* CFSGCatalogueWithAxiomMonster.Model (.inr u)) →
      block.Points → SmallerTransitiveRankBound n →
        MarkedC4.genRank J ≤ traceyPermutationGeneratorCeiling n

variable (monster : MonsterStep) (remaining : ∀ (j : CFSG.Index) [Finite j.Model] [IsSimpleGroup j.Model],
    ¬IsMulCommutative j.Model → RemainingSufficientSimpleIndexAfterReeFFourOuter j →
      ModelBoundsAfterReeFFourIndexSquare j)
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification)

include monster remaining hclass in
theorem genRank_le_ceiling {n : ℕ}
    (J : Subgroup (Equiv.Perm (Fin n))) [MulAction.IsPretransitive J (Fin n)]
    (hn : 2 ≤ n) (hbelow : SmallerTransitiveRankBound n) (hp : ¬MulAction.IsPreprimitive J (Fin n)) :
    MarkedC4.genRank J ≤ traceyPermutationGeneratorCeiling n := by
  letI : Nontrivial (Fin n) := Finite.one_lt_card_iff_nontrivial.mp
    (by simpa only [Nat.card_fin] using! (show 1<n by omega))
  let x₀ : Fin n := ⟨0,by omega⟩
  obtain ⟨block⟩ := originalMinimalBlock_nonempty (A := J) x₀ hp
  letI : Fintype block.Points := Fintype.ofFinite _
  letI : Nontrivial block.Fibre := Finite.one_lt_card_iff_nontrivial.mp
    (by have h := block.degrees_ge_two.1; omega)
  letI : MulAction.IsPreprimitive block.Component block.Fibre := block.component_preprimitive
  obtain ⟨P⟩ := publishedONanScottStructure block.Component block.Fibre
  cases P with
  | inr P =>
    letI : MulAction.IsPretransitive block.Top block.Points := block.top_pretransitive
    have htop := rank_of_faithful_transitive_action n hbelow block.Top block.Points
      block.degrees_ge_two.2 (by simpa only [Nat.card_fin] using! block.degrees_lt.2)
    exact OriginalAffineArbitraryTopOrdinaryStep.genRank_le_ceiling J block P block.base htop
  | inl D =>
    obtain ⟨i,e⟩ := CFSGCatalogueWithNativeGTwoFFour.modelWitness hclass D.Simple D.noncommutative
    cases i with
    | inl old =>
      cases old with
      | inl i =>
        exact OldNonMonsterOriginalOrdinaryStep.genRank_le_ceiling
          remaining J block D i.val i.property e block.base hbelow
      | inr u =>
        exact monster J block D u e block.base hbelow
    | inr native =>
      cases native with
      | finite j => exact NativeFinitePairModelPayload.block J block D j e block.base hbelow
      | g2 q hv =>
        exact OriginalNativeGTwoFFourOrdinaryStep.g2_genRank_le_ceiling
          J block D q hv e block.base hbelow
      | f4 q hv =>
        exact OriginalNativeGTwoFFourOrdinaryStep.f4_genRank_le_ceiling
          J block D q hv e block.base hbelow

theorem input_of_step
    (step : ∀ {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n))) [MulAction.IsPretransitive J (Fin n)],
      2 ≤ n → SmallerTransitiveRankBound n →
        MarkedC4.genRank J ≤ traceyPermutationGeneratorCeiling n) :
    TraceyPermutationGeneratorInput := by
  intro n J hn ht
  have hbound : MarkedC4.genRank J ≤ traceyPermutationGeneratorCeiling n := by
    by_contra hh
    have hbad : traceyPermutationGeneratorCeiling n < MarkedC4.genRank J := Nat.lt_of_not_ge hh
    obtain ⟨m,_,hm,H,hHtrans,hHbad,hSmaller⟩ :=
      TraceyOrdinaryGlobalFiniteModelCounterexample.exists_minimal_counterexample n hn J ht hbad
    letI := hHtrans
    exact not_lt_of_ge (step H hm hSmaller) hHbad
  obtain ⟨S,hS,hgen⟩ := MarkedC4.genRank_spec (G := J)
  exact ⟨S,hgen,hS.le.trans hbound⟩

end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueTraceyImprimitive
