module

public import SymmetricSubgroupAsymptotics.OrderMoments.PayloadOrderSelection
public import SymmetricSubgroupAsymptotics.OrderMoments.BinaryOrderFrontierTransport
public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7SmallC3PacketPartition
public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2UnipotentPrefixResidualClosure

@[expose] public section

/-!
# The weighted outside-`Fits` frontier

The outside-`Fits` subgroups of `S_n` lie in five owner families: the physical `E7` owner, the
residual pair menu, the complete regular-`C₃` family, the degree-three packet, and the large
residual. The weighted union bound turns this cover into a bound for the weighted outside ratio
(`outsideOrderRatio_le`). The first two owners have weighted forward estimates
(`PayloadOrderSelection`). Forward estimates for the other three then give the weighted outside
estimate (`outsideOrderEstimate`) and the order-moment asymptotic
(`orderMoment_asymptotic_of_sector_estimates`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.OutsideOrderPartition

open Non2UnipotentPrefixFiniteMenu RepeatedMarkerOwnerBound OrderFrontierClosure
  PayloadOrderOwners

section Union

variable {G : Type*} [Group G] [Finite G]

/-- The weighted union bound for two families. -/
theorem familyOrderSum_le_add (s : ℕ) {F A B : Set (Subgroup G)}
    (h : ∀ H ∈ F, H ∈ A ∨ H ∈ B) :
    familyOrderSum s F ≤ familyOrderSum s A + familyOrderSum s B := by
  have hu := familyOrderSum_union_le s F (fun b : Bool => if b then A else B) (by
    intro H hH
    rcases h H hH with hA | hB
    · exact ⟨true, by simpa using hA⟩
    · exact ⟨false, by simpa using hB⟩)
  simpa [Fintype.sum_bool, add_comm] using hu

theorem familyOrderSum_union_two (s : ℕ) (A B : Set (Subgroup G)) :
    familyOrderSum s (A ∪ B) ≤ familyOrderSum s A + familyOrderSum s B :=
  familyOrderSum_le_add s (fun _ hH => hH)

end Union

/-- The degree-three packet as a literal set of subgroups. -/
def PacketSet (n : ℕ) : Set (Subgroup (Equiv.Perm (Fin n))) :=
  {H | H ∈ PreE7NoPairNoC3ResidualSubgroupSet n ∧ AllPreE7ViolationOrbitsDegreeThree H}

/-- The weighted ratio of the outside-`Fits` family in degree `n`. -/
def outsideOrderRatio (s n : ℕ) : ℝ :=
  familyOrderSum s (OutsideFitsSubgroupSetAt n) / weightedBenchmark s n

/-- The weighted ratio of the complete regular-`C₃` family. -/
def c3OrderRatio (s n : ℕ) : ℝ :=
  familyOrderSum s (C3CompleteOrdinaryPhysicalAt n) / weightedBenchmark s n

/-- The weighted ratio of the degree-three packet. -/
def packetOrderRatio (s n : ℕ) : ℝ :=
  familyOrderSum s (PacketSet n) / weightedBenchmark s n

/-- The weighted ratio of the large residual. -/
def largeOrderRatio (s n : ℕ) : ℝ :=
  familyOrderSum s (PreE7NoPairNoC3LargeResidualSubgroupSet n) / weightedBenchmark s n

/-- Every outside-`Fits` subgroup lies in one of the five owner families. -/
theorem outside_cover (hTracey : TraceyBinaryFormulaInput)
    (hExceptional : TraceyBinaryExceptionalThreeInput) (n : ℕ)
    (H : Subgroup (Equiv.Perm (Fin n))) (hH : H ∈ OutsideFitsSubgroupSetAt n) :
    H ∈ E7UPOwnedPhysical hTracey hExceptional n ∪ (PreE7ResidualPairPhysical n ∪
      (C3CompleteOrdinaryPhysicalAt n ∪
        (PacketSet n ∪ PreE7NoPairNoC3LargeResidualSubgroupSet n))) := by
  by_cases hU : UPResidualOrbitCovered H
  · exact Or.inl (e7UPPhysicalOwnerMenu_covers_outside hTracey hExceptional H hH hU)
  by_cases hP : H ∈ PreE7ResidualPairPhysical n
  · exact Or.inr (Or.inl hP)
  by_cases hC : H ∈ C3CompleteOrdinaryPhysicalAt n
  · exact Or.inr (Or.inr (Or.inl hC))
  have hres : H ∈ PreE7NoPairNoC3ResidualSubgroupSet n := ⟨⟨⟨hH, hU⟩, hP⟩, hC⟩
  by_cases hT : AllPreE7ViolationOrbitsDegreeThree H
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hres, hT⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hres, hT⟩)))

/-- The weighted outside ratio is at most the sum of the five owner ratios. -/
theorem outsideOrderRatio_le (hTracey : TraceyBinaryFormulaInput)
    (hExceptional : TraceyBinaryExceptionalThreeInput) (s n : ℕ) :
    outsideOrderRatio s n ≤
      e7OrderRatio hTracey hExceptional s n +
        pairMenuOrderRatio PreE7ResidualPairCountLabel.pairCount s n + c3OrderRatio s n +
        packetOrderRatio s n + largeOrderRatio s n := by
  have hsum : familyOrderSum s (OutsideFitsSubgroupSetAt n) ≤
      familyOrderSum s (E7UPOwnedPhysical hTracey hExceptional n) +
        (familyOrderSum s (PreE7ResidualPairPhysical n) +
          (familyOrderSum s (C3CompleteOrdinaryPhysicalAt n) +
            (familyOrderSum s (PacketSet n) +
              familyOrderSum s (PreE7NoPairNoC3LargeResidualSubgroupSet n)))) := by
    refine (familyOrderSum_mono s (outside_cover hTracey hExceptional n)).trans ?_
    refine (familyOrderSum_union_two s _ _).trans (add_le_add_right ?_ _)
    refine (familyOrderSum_union_two s _ _).trans (add_le_add_right ?_ _)
    refine (familyOrderSum_union_two s _ _).trans (add_le_add_right ?_ _)
    exact familyOrderSum_union_two s _ _
  unfold outsideOrderRatio e7OrderRatio pairMenuOrderRatio c3OrderRatio packetOrderRatio
    largeOrderRatio
  rw [← add_div, ← add_div, ← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (weightedBenchmark_pos s n).le
  linarith

/-- The weighted frontier ratio in rank and parity is the weighted outside ratio in degree. -/
theorem outsideFitsOrderRatio_eq (s N ε : ℕ) :
    RemainderOrderFrontier.outsideFitsOrderRatio s N ε = outsideOrderRatio s (2 * N + ε) := by
  unfold RemainderOrderFrontier.outsideFitsOrderRatio outsideOrderRatio familyOrderSum
  congr 1
  exact finsum_comp_equiv (outsideFitsSubgroupSetEquiv N ε)
    (f := fun H : OutsideFitsSubgroupSetAt (2 * N + ε) => (Nat.card H.1 : ℝ) ^ s)

theorem outsideFrontierOrderRatio_eq (s n : ℕ) :
    outsideFrontierOrderRatio s n = outsideOrderRatio s n := by
  unfold outsideFrontierOrderRatio
  rw [outsideFitsOrderRatio_eq, MarkerDegreeForwardRow.degree_identity n]

/-- The weighted outside estimate from forward estimates for the regular-`C₃` family, the
degree-three packet, and the large residual. -/
def outsideOrderEstimate (hTracey : TraceyBinaryFormulaInput)
    (hExceptional : TraceyBinaryExceptionalThreeInput) (s : ℕ)
    (C : OrderForwardEstimate s (c3OrderRatio s))
    (K : OrderForwardEstimate s (packetOrderRatio s))
    (L : OrderForwardEstimate s (largeOrderRatio s)) :
    OrderForwardEstimate s (outsideFrontierOrderRatio s) :=
  OrderForwardEstimate.of_le
    (((((e7OrderEstimate hTracey hExceptional s).add
      (residualPairOrderEstimate hTracey hExceptional s)).add C).add K).add L) 0
    (fun n _ => by
      rw [outsideFrontierOrderRatio_eq]
      exact outsideOrderRatio_le hTracey hExceptional s n)

/-- The order-moment asymptotic from forward estimates for the three remaining owners. -/
theorem orderMoment_asymptotic_of_sector_estimates (hTracey : TraceyBinaryFormulaInput)
    (hExceptional : TraceyBinaryExceptionalThreeInput) (s : ℕ)
    (C : OrderForwardEstimate s (c3OrderRatio s))
    (K : OrderForwardEstimate s (packetOrderRatio s))
    (L : OrderForwardEstimate s (largeOrderRatio s)) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      |orderMoment s n / weightedBenchmark s n - 1| ≤ A * (2 : ℝ) ^ (-c * (n : ℝ)) :=
  orderMoment_asymptotic_of_frontier_estimates s
    (outsideOrderEstimate hTracey hExceptional s C K L)
    (Classical.choice (BinaryOrderFrontierTransport.nonempty_binaryFrontierEstimate s))

end SymmetricSubgroupAsymptotics.OrderMoments.OutsideOrderPartition

end
