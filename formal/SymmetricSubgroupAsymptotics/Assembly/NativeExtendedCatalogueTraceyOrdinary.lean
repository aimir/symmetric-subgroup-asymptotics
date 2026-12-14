import SymmetricSubgroupAsymptotics.Assembly.NativeExtendedCataloguePrimitiveOrdinary
import SymmetricSubgroupAsymptotics.Assembly.NativeExtendedCatalogueTraceyImprimitive

/-! Direct coarse Tracey assembly for the extended actual classifier.
The literal old non-M models and actual raw Y443 branch are selected once,
on the SAME original D. No old CFSGClassification, old bounded Monster head,
ordinary-rank model callback, or supplied degree induction is required.
The preexisting simple-index numerical residual remains explicit.
The two Monster branches are arguments, supplied in the final assembly. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueTraceyOrdinary
open PrimitiveSocleRawStructure CFSGReduction TraceyStrictlySmallerTransitiveActions

variable (primitiveMonster : NativeExtendedCataloguePrimitiveOrdinary.MonsterStep)
    (blockMonster : NativeExtendedCatalogueTraceyImprimitive.MonsterStep)
    (remaining : ∀ (j : CFSG.Index) [Finite j.Model] [IsSimpleGroup j.Model],
    ¬IsMulCommutative j.Model → RemainingSufficientSimpleIndexAfterReeFFourOuter j →
      ModelBoundsAfterReeFFourIndexSquare j)
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification)

include primitiveMonster blockMonster remaining hclass in
theorem genRank_le_ceiling_of_smaller {n : ℕ}
    (J : Subgroup (Equiv.Perm (Fin n))) [MulAction.IsPretransitive J (Fin n)]
    (hn : 2 ≤ n) (hbelow : SmallerTransitiveRankBound n) :
    MarkedC4.genRank J ≤ traceyPermutationGeneratorCeiling n := by
  by_cases hp : MulAction.IsPreprimitive J (Fin n)
  · exact NativeExtendedCataloguePrimitiveOrdinary.genRank_le_ceiling
      primitiveMonster remaining hclass n hn J hp hbelow
  · exact NativeExtendedCatalogueTraceyImprimitive.genRank_le_ceiling
      blockMonster remaining hclass J hn hbelow hp

include primitiveMonster blockMonster remaining hclass in
theorem traceyPermutationGeneratorInput : TraceyPermutationGeneratorInput :=
  NativeExtendedCatalogueTraceyImprimitive.input_of_step fun J _ hn hbelow =>
    genRank_le_ceiling_of_smaller primitiveMonster blockMonster remaining hclass J hn hbelow

end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueTraceyOrdinary
