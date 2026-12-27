import SymmetricSubgroupAsymptotics.OrderMoments.C3CompleteOrderEstimate
import SymmetricSubgroupAsymptotics.ConjugacyClasses.C3OwnerClassRows
import SymmetricSubgroupAsymptotics.ConjugacyClasses.C3ResidualClassRows
import SymmetricSubgroupAsymptotics.ConjugacyClasses.GrowingQuotientClassEstimate

/-!
# The complete regular-`C₃` family against the class benchmark

The class form of `C3CompleteOrderEstimate`. The complete noncritical regular-`C₃` family splits
into the high structural owners, the high semisimple owners, and the final residual
(`c3CompleteOrdinaryPhysical_three_sector_cover`). The high semisimple sector has a class forward
estimate by the class growing-quotient engine, and the three sectors add.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

open OrderMoments OrderFrontierClosure Non2UnipotentPrefixFiniteMenu OutsideOrderPartition

/-! ### The high semisimple sector -/

/-- The class ratio of the high semisimple `C₃` sector. -/
def c3SemisimpleClassRatio (s n : ℕ) : ℝ :=
  familyClassSum s (C3HighSemisimpleForward.sector n) / classBenchmark s n

theorem c3Semisimple_classMass (hOuter : SemisimpleOuterFactorPermutationBound) (s : ℕ) :
    GrowingMenuMassBound 10 (c3SemisimpleOrderCoefficient s) (fun _ _ => (1 : ℝ)) := by
  have hperm (w : ℕ) (H : Subgroup (Equiv.Perm (Fin w))) :
      (Nat.card H : ℝ) ≤ (w : ℝ) ^ w := by
    have h1 : Nat.card H ≤ Nat.card (Equiv.Perm (Fin w)) := Subgroup.card_le_card_group _
    rw [Nat.card_perm, Nat.card_fin] at h1
    exact_mod_cast h1.trans (Nat.factorial_le_pow w)
  exact growingMenuMassBound_classCoefficient 10 (by norm_num)
    C3HighSemisimpleForward.coefficient C3HighSemisimpleForward.divisor
    (fun w i => (Nat.card (C3HighSemisimpleForward.action w i) : ℝ)) s
    (fun w i b => (C3HighSemisimpleForward.data w i).coefficient_nonneg b)
    (fun w i => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
      (C3HighSemisimpleForward.divisor_one_le w i))
    (fun w i => hperm w _) (fun w i => by positivity) (fun w i => hperm w _)
    (C3HighSemisimpleForward.mass hOuter)

/-- The class form of `c3Semisimple_orderPhysical_of_sufficientHead`. -/
theorem c3Semisimple_classPhysical_of_sufficientHead
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (s : ℕ) :
    ClassGrowingPhysicalBound s (c3SemisimpleClassRatio s) 10
      (c3SemisimpleOrderCoefficient s)
      C3HighSemisimpleForward.degree (fun _ _ => 0) C3HighSemisimpleForward.delta
      C3HighSemisimpleForward.cutoff C3HighSemisimpleForward.cutoff := by
  apply classGrowingPhysicalBound_of_local s _ 10 (by decide)
    C3HighSemisimpleForward.sector C3HighSemisimpleForward.action
    C3HighSemisimpleForward.predicate _ _ _ _ _ _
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
  · exact classGrowingLocalPhysicalBound_of_completeSource s 10
      C3HighSemisimpleForward.action C3HighSemisimpleForward.predicate
      C3HighSemisimpleForward.source C3HighSemisimpleForward.coefficient
      C3HighSemisimpleForward.degree (fun _ _ => 0)
      C3HighSemisimpleForward.delta C3HighSemisimpleForward.cutoff
      C3HighSemisimpleForward.cutoff
      (fun w i => (C3HighSemisimpleForward.data w i).paddedAction)
      (fun w i => (C3HighSemisimpleForward.data w i).paddedAction_injective)
      (fun _ _ _ _ _ _ => trivial)
      (fun w i b => (C3HighSemisimpleForward.data w i).coefficient_nonneg b)
      (fun _ _ => by simp)
      (fun w i b J => (C3HighSemisimpleForward.data w i).source_bound b
        (C3HighSemisimpleForward.predicate w i b) J)

/-- The class form of `c3SemisimpleOrderEstimate`. -/
noncomputable def c3SemisimpleClassEstimate
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (hOuter : SemisimpleOuterFactorPermutationBound)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) (s : ℕ) :
    ClassForwardEstimate s (c3SemisimpleClassRatio s) :=
  growingQuotient_classForwardEstimate s _ 10 (c3SemisimpleOrderCoefficient s)
    C3HighSemisimpleForward.degree (fun _ _ => 0)
    C3HighSemisimpleForward.delta C3HighSemisimpleForward.cutoff
    C3HighSemisimpleForward.cutoff
    (by norm_num [preE7CharacterRho]) (by norm_num [preE7CharacterRho]) (by decide)
    (c3SemisimpleOrderCoefficient_nonneg s)
    C3HighSemisimpleForward.parameters (c3Semisimple_classMass hOuter s) hcoarse
    (c3Semisimple_classPhysical_of_sufficientHead hindex published8 s)

/-! ### The final residual -/

/-- The class final residual estimate. -/
noncomputable def c3ActualFinalResidualClassEstimate
    (hChief : PrimitiveTernaryChiefWeightBound (fun r => r / 3))
    (hWeight : PrimitiveTernaryThreeTenthsWeightBound)
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (h18 : DegreeEighteenTernaryHeadBound) (s : ℕ) :
    ClassForwardEstimate s (c3AcceptedClassRatio C3ActualFinalResidualPredicate s) :=
  c3AcceptedClassEstimate C3ActualFinalResidualPredicate c3ActualFinalResidualPredicate_natural
    (c3ActualFinalResidual_highFamily_eq_empty_of_sufficientHead hChief hWeight hindex
      published8 h18) s

/-! ### The three sectors -/

/-- The class ratio of the complete noncritical regular-`C₃` family. -/
def c3ClassRatio (s n : ℕ) : ℝ :=
  familyClassSum s (C3CompleteOrdinaryPhysicalAt n) / classBenchmark s n

/-- The class form of `c3OrderRatio_le_three_sectors`. -/
theorem c3ClassRatio_le_three_sectors (s n : ℕ) (hn : 3 ≤ n) :
    c3ClassRatio s n ≤
      (c3StructuralOwnerClassRatio s n + c3SemisimpleClassRatio s n) +
        c3AcceptedClassRatio C3ActualFinalResidualPredicate s n := by
  have hat : familyClassSum s (C3CompleteOrdinaryPhysicalAt n) =
      familyClassSum s (C3CompleteOrdinaryPhysicalSet (n - 3)) := by
    rw [c3CompleteOrdinaryPhysicalAt_eq_relabelled n hn, familyClassSum_relabel]
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hsub : 3 + b - 3 = b := by omega
  rw [hsub] at hat
  have hcover := familyClassSum_union_le s (C3CompleteOrdinaryPhysicalSet b)
    (c3CompleteActualPhysicalBranchFamily b) (by
      intro G hG
      rcases c3CompleteOrdinaryPhysical_three_sector_cover b G hG with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩)
  simp only [Fin.sum_univ_three, c3CompleteActualPhysicalBranchFamily] at hcover
  have hres : familyClassSum s (C3ActualFinalResidualPhysicalSet b) =
      familyClassSum s (FusionOrbitFamily ternaryRegularAction
        (FusionAcceptedOrbitPredicate ternaryRegularAction (C3ActualFinalResidualPredicate b))) :=
    familyClassSum_relabel s _ _
  rw [hres] at hcover
  unfold c3ClassRatio c3StructuralOwnerClassRatio c3SemisimpleClassRatio c3AcceptedClassRatio
  rw [if_pos hn, hsub, hat]
  exact (div_le_div_of_nonneg_right hcover (classBenchmark_pos s (3 + b)).le).trans_eq
    (by ring)

/-- The class forward estimate of the complete regular-`C₃` family. -/
noncomputable def c3ClassEstimate
    (hChief : PrimitiveTernaryChiefWeightBound (fun r => r / 3))
    (hWeight : PrimitiveTernaryThreeTenthsWeightBound)
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (h18 : DegreeEighteenTernaryHeadBound)
    (hKP : KovacsPraegerAbelianizationBound)
    (hOuter : SemisimpleOuterFactorPermutationBound)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) (s : ℕ) :
    ClassForwardEstimate s (c3ClassRatio s) :=
  ClassForwardEstimate.of_le
    (ClassForwardEstimate.add
      (ClassForwardEstimate.add
        (c3StructuralOwnerClassEstimate hChief hWeight hindex published8 h18 hKP s)
        (c3SemisimpleClassEstimate hindex published8 hOuter hcoarse s))
      (c3ActualFinalResidualClassEstimate hChief hWeight hindex published8 h18 s))
    3 (c3ClassRatio_le_three_sectors s)

end SymmetricSubgroupAsymptotics

end
