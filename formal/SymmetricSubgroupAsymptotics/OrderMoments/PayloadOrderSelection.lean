module

public import SymmetricSubgroupAsymptotics.OrderMoments.FusionOrderUnion
public import SymmetricSubgroupAsymptotics.OrderMoments.BinaryCertificateOrderMoments
public import SymmetricSubgroupAsymptotics.OrderMoments.OrderDirectEntry
public import SymmetricSubgroupAsymptotics.OrderMoments.OrderForwardAlgebra
public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2UnipotentPrefixPhysicalEstimate
public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7ResidualPairMenu

@[expose] public section

/-!
# Weighted payload selection

The weighted form of `non2OriginalFusion_payload_direct_recurrence`. The local envelopes are the
unweighted ones. The first moment of each payload carries `|J|^s`, and the pointing at the
original action `U_i` carries `|U_i|^s`. The two owners that use this engine, the physical `E7`
owner and the residual pair menu, get weighted forward estimates.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

open OrderFrontierClosure

section Menu

variable {ι : Type*} [Fintype ι]
variable (h : ι → ℕ)
variable (U : ∀ i, Subgroup (Equiv.Perm (Fin (2 * h i))))
variable (C₀ : ∀ i (N : {N : Subgroup (U i) // N.Normal}),
  Option (Non2OriginalFusionAxisPayload (h i) (U i) N))

/-- The weighted form of `non2OriginalFusionPayloadDirectRow`. -/
def payloadOrderRow (s n m : ℕ) : ℝ :=
  weightedPhysicalDirectRow h U s (non2PayloadPrefixDegree h U C₀)
    (non2PayloadLiftConstant h U C₀) (non2PayloadGapParameter h U C₀) n m

theorem payloadOrderRow_nonneg (s n m : ℕ) : 0 ≤ payloadOrderRow h U C₀ s n m :=
  weightedPhysicalDirectRow_nonneg h U s _ _ _ (non2PayloadLiftConstant_nonneg h U C₀) n m

theorem payloadOrderRow_decay (s : ℕ) (hs : ∀ i, 24 ≤ h i) (heven : ∀ i, Even (h i)) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ m ∈ Finset.range n, payloadOrderRow h U C₀ s n m ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  weightedPhysicalDirectRow_decay h U s _ (non2PayloadMarkerHalf h U C₀) _ _
    (non2PayloadPrefixDegree_lt h U C₀ hs) (non2PayloadPrefixDegree_eq_two_mul h U C₀ heven)
    (non2PayloadLiftConstant_nonneg h U C₀) (non2PayloadGapParameter_pos h U C₀ hs)

/-- The weighted form of `non2OriginalFusion_payload_direct_recurrence`. -/
theorem payload_direct_orderRecurrence (s : ℕ) (hs : ∀ i, 24 ≤ h i)
    (n : ℕ) (hn : ∀ i, 2 * h i ≤ n)
    (F : Set (Subgroup (Equiv.Perm (Fin n))))
    (P : ∀ i, Subgroup (U i × Equiv.Perm (Fin (n - 2 * h i))) → Prop)
    (hP : ∀ i, FusionOrbitNatural (U i) (P i))
    (hcover : ∀ H ∈ F, ∃ i, H ∈ FusionCanonicalFamily (U i) (hn i) (P i))
    (hexcluded : ∀ i N, C₀ i N = none → ∀ J,
      fusionSurvivingEpiCount (U i) (P i) N J = 0) :
    familyOrderSum s F / weightedBenchmark s n ≤
      ∑ m ∈ Finset.range n, payloadOrderRow h U C₀ s n m * orderMomentRatio s m := by
  apply fusionPhysicalUnion_direct_orderRecurrence h U s n hn F P hP hcover
    (non2PayloadPrefixDegree h U C₀) (non2PayloadLiftConstant h U C₀)
    (non2PayloadGapParameter h U C₀) (fun i N J => non2PayloadMomentWeight h U C₀ i N J)
  · exact non2PayloadPrefixDegree_lt h U C₀ hs
  · exact non2PayloadLiftConstant_nonneg h U C₀
  · intro i N J
    cases hc : C₀ i N with
    | none =>
        simp [hexcluded i N hc J, non2PayloadLiftConstant, non2PayloadMomentWeight, hc]
    | some A =>
        simpa [non2PayloadPrefixDegree, non2PayloadLiftConstant,
          non2PayloadGapParameter, non2PayloadMomentWeight, hc] using
          A.certificate.fusionSurvivingEpiCount_le
            (U i) N A.base A.base_surjective A.moduleChart (P i) J
  · intro i N
    cases hc : C₀ i N with
    | none =>
        simpa [non2PayloadMomentWeight, non2PayloadPrefixDegree, hc] using
          orderMoment_nonneg s (n - 2 * h i)
    | some A =>
        simpa [non2PayloadMomentWeight, non2PayloadPrefixDegree, hc,
          Non2OriginalFusionCertificate.momentWeight,
          Non2OriginalFusionCertificate.prefixDegree, pow_one, one_mul] using
          OriginalCentralCutFusion.momentWeight_orderMoment_le A.M A.certificate.cut
            A.topAction A.topAction_injective A.topBase A.topBase_surjective
            s (n - 2 * h i) 1

end Menu

namespace PayloadOrderOwners

open Non2UnipotentPrefixFiniteMenu

/-- The weighted direct row of the physical `E7` owner. -/
def e7OrderRow (hTracey : TraceyBinaryFormulaInput)
    (hExceptional : TraceyBinaryExceptionalThreeInput) (s n m : ℕ) : ℝ :=
  payloadOrderRow pairCount sourceAction
    (fun i N => some (axisPayload hTracey hExceptional i N)) s n m

/-- The weighted form of `e7UPOwnedPhysical_direct_recurrence`. -/
theorem e7_orderRecurrence (hTracey : TraceyBinaryFormulaInput)
    (hExceptional : TraceyBinaryExceptionalThreeInput) (s n : ℕ) (hn : 512 ≤ n) :
    familyOrderSum s (E7UPOwnedPhysical hTracey hExceptional n) / weightedBenchmark s n ≤
      ∑ m ∈ Finset.range n, e7OrderRow hTracey hExceptional s n m * orderMomentRatio s m := by
  apply payload_direct_orderRecurrence pairCount sourceAction
    (fun i N => some (axisPayload hTracey hExceptional i N)) s
    (fun i => PairCountLabel.pairCount_ge_24 i.1) n
    (fun i => (PairCountLabel.sourceDegree_le_512 i.1).trans hn)
    (E7UPOwnedPhysical hTracey hExceptional n) (fun _ _ => True)
  · intro i _ _ _
    trivial
  · intro H hH
    exact e7UPCertifiedPhysical_cover hTracey hExceptional n hn H
      ((e7UPOwnedPhysical_iff_certified hTracey hExceptional).mp hH)
  · intro i N hnone J
    simp at hnone

/-- The weighted ratio of the physical `E7` owner. -/
def e7OrderRatio (hTracey : TraceyBinaryFormulaInput)
    (hExceptional : TraceyBinaryExceptionalThreeInput) (s n : ℕ) : ℝ :=
  familyOrderSum s (E7UPOwnedPhysical hTracey hExceptional n) / weightedBenchmark s n

/-- The weighted form of `e7UPOwnedPhysical_exponentialForwardEstimate`. -/
def e7OrderEstimate (hTracey : TraceyBinaryFormulaInput)
    (hExceptional : TraceyBinaryExceptionalThreeInput) (s : ℕ) :
    OrderForwardEstimate s (e7OrderRatio hTracey hExceptional s) :=
  OrderForwardEstimate.ofRow (e7OrderRow hTracey hExceptional s) 512
    (fun n m => payloadOrderRow_nonneg _ _ _ s n m)
    (fun n hn => e7_orderRecurrence hTracey hExceptional s n hn)
    (payloadOrderRow_decay _ _ _ s (fun i => PairCountLabel.pairCount_ge_24 i.1)
      (fun i => PairCountLabel.pairCount_even i.1))

section PairMenu

variable {κ : Type*} [Fintype κ] (w : κ → ℕ)

/-- The weighted direct row of a finite residual pair menu. -/
def pairMenuOrderRow (hTracey : TraceyBinaryFormulaInput)
    (hExceptional : TraceyBinaryExceptionalThreeInput)
    (hs : ∀ k, 24 ≤ w k) (heven : ∀ k, Even (w k)) (s n m : ℕ) : ℝ :=
  payloadOrderRow (preE7PairMenuHalfWidth w) (preE7PairMenuAction w)
    (fun i N => some (preE7PairMenuAxisPayload w hTracey hExceptional hs heven i N)) s n m

/-- The weighted form of `preE7PairMenuPhysical_direct_recurrence`. -/
theorem pairMenu_orderRecurrence (hTracey : TraceyBinaryFormulaInput)
    (hExceptional : TraceyBinaryExceptionalThreeInput)
    (hs : ∀ k, 24 ≤ w k) (heven : ∀ k, Even (w k)) (s n : ℕ)
    (hn : ∀ i : PreE7PairMenuIndex w, 2 * preE7PairMenuHalfWidth w i ≤ n) :
    familyOrderSum s (PreE7PairMenuPhysical w n) / weightedBenchmark s n ≤
      ∑ m ∈ Finset.range n,
        pairMenuOrderRow w hTracey hExceptional hs heven s n m * orderMomentRatio s m := by
  apply payload_direct_orderRecurrence (preE7PairMenuHalfWidth w) (preE7PairMenuAction w)
    (fun i N => some (preE7PairMenuAxisPayload w hTracey hExceptional hs heven i N)) s
    (fun i => hs i.1) n hn (PreE7PairMenuPhysical w n)
    (fun i => preE7Predicate (2 * preE7PairMenuHalfWidth w i) i.2.1
      (n - 2 * preE7PairMenuHalfWidth w i))
  · intro i
    exact preE7Predicate_natural (2 * preE7PairMenuHalfWidth w i) i.2.1
      (n - 2 * preE7PairMenuHalfWidth w i)
  · intro H hH
    rcases hH with ⟨i, hi, hH⟩
    exact ⟨i, hH⟩
  · intro i N hnone J
    simp at hnone

/-- The weighted ratio of a finite residual pair menu. -/
def pairMenuOrderRatio (s n : ℕ) : ℝ :=
  familyOrderSum s (PreE7PairMenuPhysical w n) / weightedBenchmark s n

/-- The weighted form of `preE7PairMenuPhysical_exponentialForwardEstimate`. -/
def pairMenuOrderEstimate (hTracey : TraceyBinaryFormulaInput)
    (hExceptional : TraceyBinaryExceptionalThreeInput)
    (hs : ∀ k, 24 ≤ w k) (heven : ∀ k, Even (w k))
    (widthBound : ℕ) (hwidth : ∀ k, 2 * w k ≤ widthBound) (s : ℕ) :
    OrderForwardEstimate s (pairMenuOrderRatio w s) :=
  OrderForwardEstimate.ofRow (pairMenuOrderRow w hTracey hExceptional hs heven s) widthBound
    (fun n m => payloadOrderRow_nonneg _ _ _ s n m)
    (fun n hn => pairMenu_orderRecurrence w hTracey hExceptional hs heven s n
      (fun i => (hwidth i.1).trans hn))
    (payloadOrderRow_decay _ _ _ s (fun i => hs i.1) (fun i => heven i.1))

end PairMenu

/-- The weighted form of `preE7ResidualPairPhysical_exponentialForwardEstimate`. -/
def residualPairOrderEstimate (hTracey : TraceyBinaryFormulaInput)
    (hExceptional : TraceyBinaryExceptionalThreeInput) (s : ℕ) :
    OrderForwardEstimate s (pairMenuOrderRatio PreE7ResidualPairCountLabel.pairCount s) :=
  pairMenuOrderEstimate PreE7ResidualPairCountLabel.pairCount hTracey hExceptional
    PreE7ResidualPairCountLabel.pairCount_ge_24 PreE7ResidualPairCountLabel.pairCount_even 6144
    PreE7ResidualPairCountLabel.sourceDegree_le_6144 s

end PayloadOrderOwners

end SymmetricSubgroupAsymptotics.OrderMoments

end
