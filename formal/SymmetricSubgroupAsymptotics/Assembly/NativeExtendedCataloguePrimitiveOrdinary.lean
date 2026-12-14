module

public import SymmetricSubgroupAsymptotics.Assembly.NativePrimitiveOrdinaryConsumers
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGCatalogueWithNativeGTwoFFourData
public import SymmetricSubgroupAsymptotics.GroupTheory.OldNonMonsterPrimitiveOrdinary
public import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineCoarseOrdinaryComplete

@[expose] public section

/-! Primitive coarse induction on the extended classifier: old literal
non-M branches, actual raw Y443 and actual native G2/F4. The existing numerical index residual
is retained. No old CFSGClassification, bounded old Monster head, new rank
callback, or global Tracey theorem occurs.

The Monster branch is the argument `monster : MonsterStep`. Its proof, `ActualRawMonsterPrimitiveOrdinary.genRank_le_ceiling`, needs 6 GB of
imports that the other branches do not; the final assembly supplies it, so that
`NativeExtendedCatalogueTraceyOrdinary`, which loads all its imports in full, stays below the 16 GiB limit. -/
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeExtendedCataloguePrimitiveOrdinary
open PrimitiveSocleRawStructure CFSGReduction TraceyStrictlySmallerTransitiveActions

/-- The bound for primitive actions whose socle factor is the Monster. Proved by `ActualRawMonsterPrimitiveOrdinary.genRank_le_ceiling`. -/
def MonsterStep : Prop :=
  ∀ {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    [FaithfulSMul G X] [Nontrivial X] [MulAction.IsPreprimitive G X]
    (D : NonaffineData G X) (u),
    (D.Simple ≃* CFSGCatalogueWithAxiomMonster.Model (.inr u)) →
      MarkedC4.genRank G ≤ traceyPermutationGeneratorCeiling (Nat.card X)

variable (monster : MonsterStep) (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
    ¬IsMulCommutative i.Model → RemainingSufficientSimpleIndexAfterReeFFourOuter i →
      ModelBoundsAfterReeFFourIndexSquare i)
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification)

include monster remaining hclass in
theorem nonaffine_genRank_le_ceiling
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    [FaithfulSMul G X] [Nontrivial X] [MulAction.IsPreprimitive G X]
    (D : NonaffineData G X) (hbelow : SmallerTransitiveRankBound (Nat.card X)) :
    MarkedC4.genRank G ≤ traceyPermutationGeneratorCeiling (Nat.card X) := by
  obtain ⟨i,e⟩ := CFSGCatalogueWithNativeGTwoFFour.modelWitness hclass D.Simple D.noncommutative
  cases i with
  | inl old =>
    cases old with
    | inl i =>
      exact OldNonMonsterPrimitiveOrdinary.genRank_le_ceiling remaining D i.val i.property e hbelow
    | inr u => exact monster D u e
  | inr native =>
    cases native with
    | finite j => exact NativePrimitiveOrdinaryConsumers.finite_genRank_le_ceiling D j e hbelow
    | g2 q hv => exact NativePrimitiveOrdinaryConsumers.g2_genRank_le_ceiling D q hv e hbelow
    | f4 q hv => exact NativePrimitiveOrdinaryConsumers.f4_genRank_le_ceiling D q hv e hbelow

include monster remaining hclass in
theorem genRank_le_ceiling (n : ℕ) (hn : 2 ≤ n)
    (J : Subgroup (Equiv.Perm (Fin n)))
    (hprimitive : MulAction.IsPreprimitive J (Fin n))
    (hbelow : SmallerTransitiveRankBound n) :
    MarkedC4.genRank J ≤ traceyPermutationGeneratorCeiling n := by
  letI : Nontrivial (Fin n) := Finite.one_lt_card_iff_nontrivial.mp
    (by simpa only [Nat.card_fin] using! (show 1<n by omega))
  letI : MulAction.IsPreprimitive J (Fin n) := hprimitive
  obtain ⟨P⟩ := publishedONanScottStructure J (Fin n)
  cases P with
  | inr P =>
    exact PrimitiveAffineCoarseOrdinaryComplete.genRank_le_ceiling n hn J P hprimitive
  | inl D =>
    simpa only [Nat.card_fin] using! nonaffine_genRank_le_ceiling monster remaining hclass D
      (by simpa only [Nat.card_fin] using! hbelow)

end SymmetricSubgroupAsymptotics.NativeExtendedCataloguePrimitiveOrdinary
