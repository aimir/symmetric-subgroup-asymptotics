import SymmetricSubgroupAsymptotics.Assembly.CFSGSufficientC3FinalPhysicalContinuationDirect
import SymmetricSubgroupAsymptotics.OrderMoments.C3OwnerOrderRows
import SymmetricSubgroupAsymptotics.OrderMoments.C3ResidualOrderRows
import SymmetricSubgroupAsymptotics.OrderMoments.GrowingQuotientOrderEstimate
import SymmetricSubgroupAsymptotics.OrderMoments.OutsideOrderPartition

/-!
# The complete regular-`C₃` family weighted by order

The complete noncritical regular-`C₃` family splits into the high structural owners, the high
semisimple owners, and the final residual (`c3CompleteOrdinaryPhysical_three_sector_cover`).
This file proves the weighted forward estimate of the high semisimple sector with the weighted
growing-quotient engine, instantiates the final residual estimate, and adds the three sectors.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

open OrderFrontierClosure Non2UnipotentPrefixFiniteMenu OutsideOrderPartition

/-! ### The high semisimple sector -/

/-- The weighted ratio of the high semisimple `C₃` sector. -/
def c3SemisimpleOrderRatio (s n : ℕ) : ℝ :=
  familyOrderSum s (C3HighSemisimpleForward.sector n) / weightedBenchmark s n

/-- The coefficients of the high semisimple menu, with the factor `|U|^s`. -/
def c3SemisimpleOrderCoefficient (s w : ℕ) (i : C3HighSemisimpleForward.Index w) (b : ℕ) :
    ℝ :=
  (Nat.card (C3HighSemisimpleForward.action w i) : ℝ) ^ s *
    C3HighSemisimpleForward.coefficient w i b

theorem c3SemisimpleOrderCoefficient_nonneg (s w : ℕ) (i : C3HighSemisimpleForward.Index w)
    (b : ℕ) : 0 ≤ c3SemisimpleOrderCoefficient s w i b :=
  mul_nonneg (by positivity) ((C3HighSemisimpleForward.data w i).coefficient_nonneg b)

theorem c3Semisimple_orderMass (hOuter : SemisimpleOuterFactorPermutationBound) (s : ℕ) :
    GrowingMenuMassBound 10 (c3SemisimpleOrderCoefficient s) C3HighSemisimpleForward.divisor := by
  apply growingMenuMassBound_of_le 10 (by norm_num) C3HighSemisimpleForward.coefficient _ _ 1 s
    zero_le_one (fun w i b => (C3HighSemisimpleForward.data w i).coefficient_nonneg b)
    (fun w i => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
      (C3HighSemisimpleForward.divisor_one_le w i))
    _ (C3HighSemisimpleForward.mass hOuter)
  intro w i b
  have hU : (Nat.card (C3HighSemisimpleForward.action w i) : ℝ) ≤ (w : ℝ) ^ w := by
    have h1 : Nat.card (C3HighSemisimpleForward.action w i) ≤
        Nat.card (Equiv.Perm (Fin w)) := Subgroup.card_le_card_group _
    rw [Nat.card_perm, Nat.card_fin] at h1
    exact_mod_cast h1.trans (Nat.factorial_le_pow w)
  unfold c3SemisimpleOrderCoefficient
  rw [one_mul, pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hU s)
    ((C3HighSemisimpleForward.data w i).coefficient_nonneg b)

/-- The weighted form of `C3HighSemisimpleForward.physical_of_sufficientHead`. -/
theorem c3Semisimple_orderPhysical_of_sufficientHead
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (s : ℕ) :
    GrowingQuotientOrderPhysicalBound s (c3SemisimpleOrderRatio s) 10
      (c3SemisimpleOrderCoefficient s) C3HighSemisimpleForward.divisor
      C3HighSemisimpleForward.degree (fun _ _ => 0) C3HighSemisimpleForward.delta
      C3HighSemisimpleForward.cutoff C3HighSemisimpleForward.cutoff := by
  apply growingQuotientOrderPhysicalBound_of_local s _ 10 (by decide)
    C3HighSemisimpleForward.sector C3HighSemisimpleForward.action
    C3HighSemisimpleForward.predicate _ _ _ _ _ _ _
    (Filter.Eventually.of_forall (fun _ => le_rfl)) ?_ ?_
  · intro n G hG
    obtain ⟨j, hn, hmem⟩ :=
      c3PhysicalHighSemisimpleOwner_finiteFusionCover_of_sufficientHead hindex published8 G hG
    let w := c3SemisimpleHighWidth j.1
    have hw : w = 10 ∨ w = 12 := by
      dsimp [w, c3SemisimpleHighWidth]
      split <;> simp
    let i : C3HighSemisimpleForward.Index w :=
      ⟨c3HighSemisimpleAction j, hw, ⟨c3HighSemisimpleCompression j⟩⟩
    let k : GrowingQuotientPhysicalIndex (ι := C3HighSemisimpleForward.Index) 10 n :=
      ⟨⟨w, Finset.mem_Ico.mpr ⟨by rcases hw with h | h <;> omega, by omega⟩⟩, i⟩
    exact ⟨k, hmem⟩
  · exact growingQuotientOrderLocalPhysicalBound_of_completeSource s 10
      C3HighSemisimpleForward.action C3HighSemisimpleForward.predicate
      C3HighSemisimpleForward.source C3HighSemisimpleForward.coefficient
      C3HighSemisimpleForward.divisor C3HighSemisimpleForward.degree (fun _ _ => 0)
      C3HighSemisimpleForward.delta C3HighSemisimpleForward.cutoff
      C3HighSemisimpleForward.cutoff
      (fun w i => (C3HighSemisimpleForward.data w i).paddedAction)
      (fun w i => (C3HighSemisimpleForward.data w i).paddedAction_injective)
      (fun _ _ _ _ _ _ => trivial)
      (fun w i b => (C3HighSemisimpleForward.data w i).coefficient_nonneg b)
      (fun _ _ => rfl) (fun _ _ => by simp)
      (fun w i b J => (C3HighSemisimpleForward.data w i).source_bound b
        (C3HighSemisimpleForward.predicate w i b) J)

/-- The weighted form of `C3HighSemisimpleForward.forwardEstimate_of_sufficientHead`. -/
noncomputable def c3SemisimpleOrderEstimate
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (hOuter : SemisimpleOuterFactorPermutationBound)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) (s : ℕ) :
    OrderForwardEstimate s (c3SemisimpleOrderRatio s) :=
  growingQuotient_orderForwardEstimate s _ 10 (c3SemisimpleOrderCoefficient s)
    C3HighSemisimpleForward.divisor C3HighSemisimpleForward.degree (fun _ _ => 0)
    C3HighSemisimpleForward.delta C3HighSemisimpleForward.cutoff
    C3HighSemisimpleForward.cutoff
    (by norm_num [preE7CharacterRho]) (by norm_num [preE7CharacterRho]) (by decide)
    (c3SemisimpleOrderCoefficient_nonneg s)
    (fun w i => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
      (C3HighSemisimpleForward.divisor_one_le w i))
    C3HighSemisimpleForward.parameters (c3Semisimple_orderMass hOuter s) hcoarse
    (c3Semisimple_orderPhysical_of_sufficientHead hindex published8 s)

/-! ### The final residual -/

/-- The weighted final residual estimate. -/
noncomputable def c3ActualFinalResidualOrderEstimate
    (hChief : PrimitiveTernaryChiefWeightBound (fun r => r / 3))
    (hWeight : PrimitiveTernaryThreeTenthsWeightBound)
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (h18 : DegreeEighteenTernaryHeadBound) (s : ℕ) :
    OrderForwardEstimate s (c3AcceptedOrderRatio C3ActualFinalResidualPredicate s) :=
  c3AcceptedOrderEstimate C3ActualFinalResidualPredicate c3ActualFinalResidualPredicate_natural
    (c3ActualFinalResidual_highFamily_eq_empty_of_sufficientHead hChief hWeight hindex
      published8 h18) s

/-! ### The three sectors -/

theorem c3CompleteOrdinaryPhysicalAt_eq_relabelled (n : ℕ) (hn : 3 ≤ n) :
    C3CompleteOrdinaryPhysicalAt n =
      FusionRelabelledFamily (c3AmbientPointEquiv n hn)
        (C3CompleteOrdinaryPhysicalSet (n - 3)) := by
  ext G
  simp only [C3CompleteOrdinaryPhysicalAt, dif_pos hn, Set.mem_setOf_eq,
    FusionRelabelledFamily, Set.mem_range]
  constructor
  · intro hG
    refine ⟨⟨_, hG⟩, ?_⟩
    simpa only [Equiv.symm_symm] using relabelSubgroup_symm (c3AmbientPointEquiv n hn).symm G
  · rintro ⟨H, rfl⟩
    simpa only [relabelSubgroup_symm] using H.2

/-- The weighted form of `c3CompleteOrdinaryRatio_le_three_sectors`. -/
theorem c3OrderRatio_le_three_sectors (s n : ℕ) (hn : 3 ≤ n) :
    c3OrderRatio s n ≤
      (c3StructuralOwnerOrderRatio s n + c3SemisimpleOrderRatio s n) +
        c3AcceptedOrderRatio C3ActualFinalResidualPredicate s n := by
  have hat : familyOrderSum s (C3CompleteOrdinaryPhysicalAt n) =
      familyOrderSum s (C3CompleteOrdinaryPhysicalSet (n - 3)) := by
    rw [c3CompleteOrdinaryPhysicalAt_eq_relabelled n hn, familyOrderSum_relabel]
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hsub : 3 + b - 3 = b := by omega
  rw [hsub] at hat
  have hcover := familyOrderSum_union_le s (C3CompleteOrdinaryPhysicalSet b)
    (c3CompleteActualPhysicalBranchFamily b) (by
      intro G hG
      rcases c3CompleteOrdinaryPhysical_three_sector_cover b G hG with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩)
  simp only [Fin.sum_univ_three, c3CompleteActualPhysicalBranchFamily] at hcover
  have hres : familyOrderSum s (C3ActualFinalResidualPhysicalSet b) =
      familyOrderSum s (FusionOrbitFamily ternaryRegularAction
        (FusionAcceptedOrbitPredicate ternaryRegularAction (C3ActualFinalResidualPredicate b))) :=
    familyOrderSum_relabel s _ _
  rw [hres] at hcover
  unfold c3OrderRatio c3StructuralOwnerOrderRatio c3SemisimpleOrderRatio c3AcceptedOrderRatio
  rw [if_pos hn, hsub, hat]
  exact (div_le_div_of_nonneg_right hcover (weightedBenchmark_pos s (3 + b)).le).trans_eq
    (by ring)

/-- The weighted forward estimate of the complete regular-`C₃` family. -/
noncomputable def c3OrderEstimate
    (hChief : PrimitiveTernaryChiefWeightBound (fun r => r / 3))
    (hWeight : PrimitiveTernaryThreeTenthsWeightBound)
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (h18 : DegreeEighteenTernaryHeadBound)
    (hKP : KovacsPraegerAbelianizationBound)
    (hOuter : SemisimpleOuterFactorPermutationBound)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) (s : ℕ) :
    OrderForwardEstimate s (c3OrderRatio s) :=
  OrderForwardEstimate.of_le
    (OrderForwardEstimate.add
      (OrderForwardEstimate.add
        (c3StructuralOwnerOrderEstimate hChief hWeight hindex published8 h18 hKP s)
        (c3SemisimpleOrderEstimate hindex published8 hOuter hcoarse s))
      (c3ActualFinalResidualOrderEstimate hChief hWeight hindex published8 h18 s))
    3 (c3OrderRatio_le_three_sectors s)

end SymmetricSubgroupAsymptotics.OrderMoments
