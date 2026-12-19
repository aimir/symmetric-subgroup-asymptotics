import SymmetricSubgroupAsymptotics.Primitive.OriginalFourPointSixteenSharpStep
import SymmetricSubgroupAsymptotics.Primitive.Wreath.ActualWreathPrimeTopChiefOrdinaryBudget
import SymmetricSubgroupAsymptotics.GroupTheory.EightPointFaithfulActionHalfDegreeReduction
import SymmetricSubgroupAsymptotics.GroupTheory.OriginalTernaryBoundedSharpStep
import SymmetricSubgroupAsymptotics.Primitive.OriginalAffineBoundedSharpCFSGReduction
import SymmetricSubgroupAsymptotics.Primitive.OriginalAffineEightTwoBlockSharpStep
import SymmetricSubgroupAsymptotics.Binary.ElementarySylowEightFaithfulActionOrdinary
import SymmetricSubgroupAsymptotics.Binary.SylowNonelementaryPermutationQuarterGenerators
import SymmetricSubgroupAsymptotics.Binary.BinarySixteenTwoGroupSharpStep
import SymmetricSubgroupAsymptotics.Binary.BinaryBlockCentralBinomialOrdinaryStep
import SymmetricSubgroupAsymptotics.Primitive.CFSGSmallActionPrimeProductExclusion

/-! Refine the TWO DISTINCT actual sporadic residuals by the proved
prime-product exclusions. The original top witness and global minimal
failed-half witness are preserved literally; only an independently proved
non-exclusion field is appended. Seventeen tags remain unclaimed.
No cardinality, finite-model, or generator callback is introduced. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.OriginalAffineBoundedSharpPrimeProductSporadicReduction
open TraceySharpHalfDegreeNumerics EightPointHalfDegreeFiniteModelReduction
open CFSGSmallActionPrimeProductExclusion

abbrev RefinedActualTopObstruction {G X : Type} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] :=
  {w : ElementarySylowEightFaithfulActionOrdinary.ActualSporadicObstruction (G := G) (X := X) //
    ¬Excluded w.obstruction.sporadic}

abbrev RefinedGlobalCounterexample (b : ℕ) :=
  {w : PrimitiveSporadicCounterexample b // ¬Excluded w.sporadic}

def refine_actual_top {G X : Type} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X]
    (w : ElementarySylowEightFaithfulActionOrdinary.ActualSporadicObstruction (G := G) (X := X)) :
    RefinedActualTopObstruction (G := G) (X := X) :=
  ⟨w,not_excluded_of_degree_le_ten w.obstruction.socle w.obstruction.sporadic
    w.obstruction.equiv (by simp only [Nat.card_fin]; decide)⟩

def refine_global {b : ℕ} (hb : b ≤ 10) (w : PrimitiveSporadicCounterexample b) :
    RefinedGlobalCounterexample b :=
  ⟨w,not_excluded_of_degree_le_ten w.socle w.sporadic w.equiv
    (by simpa only [Nat.card_fin] using! w.degree_le.trans hb)⟩

variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))
    [MulAction.IsPretransitive J (Fin n)] {x₀ : Fin n}
    (block : OriginalMinimalBlock (A := J) x₀) [Fintype block.Points]
    (P : PrimitiveAffineProfile block.Component block.Fibre)

end SymmetricSubgroupAsymptotics.OriginalAffineBoundedSharpPrimeProductSporadicReduction
