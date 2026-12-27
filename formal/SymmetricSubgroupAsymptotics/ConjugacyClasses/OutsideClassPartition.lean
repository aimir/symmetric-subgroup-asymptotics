import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassFrontierClosure
import SymmetricSubgroupAsymptotics.ConjugacyClasses.PayloadClassSums
import SymmetricSubgroupAsymptotics.ConjugacyClasses.C3CompleteClassEstimate
import SymmetricSubgroupAsymptotics.ConjugacyClasses.PacketClassEstimate
import SymmetricSubgroupAsymptotics.ConjugacyClasses.LargeResidualClassEstimate
import SymmetricSubgroupAsymptotics.OrderMoments.OutsideOrderPartition

/-!
# The class outside-`Fits` frontier

The class form of `OutsideOrderPartition`. The outside-`Fits` subgroups lie in five owner
families (`OutsideOrderPartition.outside_cover`), so the class union bound gives
`outsideDegreeClassRatio_le`. The payload recurrences of the physical `E7` owner and the
residual pair menu are class forward estimates (`e7ClassEstimate`, `pairClassEstimate`).
Forward estimates for the other three owners then give the class outside estimate
(`outsideClassEstimate`) and, at `s = 0`, the number of conjugacy classes of subgroups
(`subgroupClassCount_asymptotic_of_sector_estimates`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OutsideClassPartition

open OrderMoments OutsideOrderPartition Non2UnipotentPrefixFiniteMenu PayloadClassSums
  ClassFrontierClosure RemainderClassFrontier RepeatedMarkerOwnerBound

/-- The class union bound for two families. -/
theorem familyClassSum_union_two {X : Type*} [Finite X] (s : ℕ)
    (A B : Set (Subgroup (Equiv.Perm X))) :
    familyClassSum s (A ∪ B) ≤ familyClassSum s A + familyClassSum s B :=
  BinaryClassRecurrence.familyClassSum_le_add s (fun _ hH => hH)

/-- The class ratio of the outside-`Fits` family in degree `n`. -/
def outsideDegreeClassRatio (s n : ℕ) : ℝ :=
  familyClassSum s (OutsideFitsSubgroupSetAt n) / classBenchmark s n

theorem outsideClassRatio_eq (s N ε : ℕ) :
    outsideClassRatio s N ε = outsideDegreeClassRatio s (2 * N + ε) := rfl

theorem outsideFrontierClassRatio_eq (s n : ℕ) :
    outsideFrontierClassRatio s n = outsideDegreeClassRatio s n := by
  unfold outsideFrontierClassRatio
  rw [outsideClassRatio_eq, MarkerDegreeForwardRow.degree_identity n]

section Owners

variable (hTracey : TraceyBinaryFormulaInput) (hExceptional : TraceyBinaryExceptionalThreeInput)

/-- The physical `E7` owner against the class benchmark. -/
noncomputable def e7ClassEstimate (s : ℕ)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    ClassForwardEstimate s (e7ClassRatio hTracey hExceptional s) :=
  ClassForwardEstimate.ofDecay (e7Scalar hTracey hExceptional s) (e7Row hTracey hExceptional s)
    512 (fun n m => e7Row_nonneg hTracey hExceptional s n m)
    (fun n hn => e7_classRecurrence hTracey hExceptional s n hn)
    (e7Scalar_decay hTracey hExceptional s hcoarse) (e7Row_decay hTracey hExceptional s)

/-- The residual pair menu against the class benchmark. -/
noncomputable def pairClassEstimate (s : ℕ)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    ClassForwardEstimate s (pairClassRatio s) :=
  ClassForwardEstimate.ofDecay (pairScalar hTracey hExceptional s)
    (pairRow hTracey hExceptional s) 6144 (fun n m => pairRow_nonneg hTracey hExceptional s n m)
    (fun n hn => pair_classRecurrence hTracey hExceptional s n hn)
    (pairScalar_decay hTracey hExceptional s hcoarse) (pairRow_decay hTracey hExceptional s)

/-- The class outside ratio is at most the sum of the five owner ratios. -/
theorem outsideDegreeClassRatio_le (s n : ℕ) :
    outsideDegreeClassRatio s n ≤
      e7ClassRatio hTracey hExceptional s n + pairClassRatio s n + c3ClassRatio s n +
        packetClassRatio s n + largeClassRatio s n := by
  have hsum : familyClassSum s (OutsideFitsSubgroupSetAt n) ≤
      familyClassSum s (E7UPOwnedPhysical hTracey hExceptional n) +
        (familyClassSum s (PreE7ResidualPairPhysical n) +
          (familyClassSum s (C3CompleteOrdinaryPhysicalAt n) +
            (familyClassSum s (PacketSet n) +
              familyClassSum s (PreE7NoPairNoC3LargeResidualSubgroupSet n)))) := by
    refine (familyClassSum_mono s (outside_cover hTracey hExceptional n)).trans ?_
    refine (familyClassSum_union_two s _ _).trans (add_le_add le_rfl ?_)
    refine (familyClassSum_union_two s _ _).trans (add_le_add le_rfl ?_)
    refine (familyClassSum_union_two s _ _).trans (add_le_add le_rfl ?_)
    exact familyClassSum_union_two s _ _
  unfold outsideDegreeClassRatio e7ClassRatio pairClassRatio c3ClassRatio packetClassRatio
    largeClassRatio
  rw [← add_div, ← add_div, ← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (classBenchmark_pos s n).le
  linarith

/-- The class outside estimate from class forward estimates for the regular-`C₃` family, the
degree-three packet, and the large residual. -/
noncomputable def outsideClassEstimate
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) (s : ℕ)
    (C : ClassForwardEstimate s (c3ClassRatio s))
    (K : ClassForwardEstimate s (packetClassRatio s))
    (L : ClassForwardEstimate s (largeClassRatio s)) :
    ClassForwardEstimate s (outsideFrontierClassRatio s) :=
  ClassForwardEstimate.of_le
    (((((e7ClassEstimate hTracey hExceptional s hcoarse).add
      (pairClassEstimate hTracey hExceptional s hcoarse)).add C).add K).add L) 0
    (fun n _ => by
      rw [outsideFrontierClassRatio_eq]
      exact outsideDegreeClassRatio_le hTracey hExceptional s n)

include hTracey hExceptional in
/-- The class moments from the critical estimate, the binary frontier, and forward estimates
for the three remaining owners. -/
theorem classMoment_asymptotic_of_sector_estimates
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) (s : ℕ)
    (hcritical : ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      |criticalClassMomentRatio s n - 1| ≤ A * (2 : ℝ) ^ (-a * (n : ℝ)))
    (B : ClassForwardEstimate s (binaryFrontierClassRatio s))
    (C : ClassForwardEstimate s (c3ClassRatio s))
    (K : ClassForwardEstimate s (packetClassRatio s))
    (L : ClassForwardEstimate s (largeClassRatio s)) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      |classMoment s n / classBenchmark s n - 1| ≤ A * (2 : ℝ) ^ (-c * (n : ℝ)) :=
  classMoment_asymptotic_of_frontier_estimates s hcritical
    (outsideClassEstimate hTracey hExceptional hcoarse s C K L) B

include hTracey hExceptional in
/-- The number of conjugacy classes of subgroups from forward estimates for the three
remaining owners at `s = 0`. -/
theorem subgroupClassCount_asymptotic_of_sector_estimates
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (C : ClassForwardEstimate 0 (c3ClassRatio 0))
    (K : ClassForwardEstimate 0 (packetClassRatio 0))
    (L : ClassForwardEstimate 0 (largeClassRatio 0)) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      |(subgroupClassCount n : ℝ) / classBenchmark 0 n - 1| ≤ A * (2 : ℝ) ^ (-c * (n : ℝ)) :=
  subgroupClassCount_asymptotic_of_outside_estimate hcoarse
    (outsideClassEstimate hTracey hExceptional hcoarse 0 C K L)

end Owners

end SymmetricSubgroupAsymptotics.OutsideClassPartition

end
