module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassMenuRecurrence
public import SymmetricSubgroupAsymptotics.OrderMoments.PayloadOrderSelection

@[expose] public section

/-!
# Class sums of the payload menus

The class form of `PayloadOrderSelection`. A payload certificate bounds the surviving epimorphisms
by the local factor times its moment weight, and the moment weight has order moments of every
power (`OriginalCentralCutFusion.momentWeight_orderMoment_le`). So the class menu recurrence
applies to every payload menu (`payload_classRecurrence`). The two owners outside `Fits` that use
this engine are the physical `E7` owner (`e7_classRecurrence`) and the residual pair menu
(`pairMenu_classRecurrence`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.PayloadClassSums

open OrderMoments ClassMenu

section Menu

variable {ι : Type*} [Fintype ι]
variable (h : ι → ℕ)
variable (U : ∀ i, Subgroup (Equiv.Perm (Fin (2 * h i))))
variable (C₀ : ∀ i (N : {N : Subgroup (U i) // N.Normal}),
  Option (Non2OriginalFusionAxisPayload (h i) (U i) N))

/-- The hot parts of a payload menu. -/
def scalar (s n : ℕ) : ℝ :=
  menuScalar h U s (non2PayloadPrefixDegree h U C₀) (non2PayloadLiftConstant h U C₀)
    (non2PayloadGapParameter h U C₀) n

/-- The cold parts of a payload menu. -/
def row (s n m : ℕ) : ℝ :=
  menuRow h U s (non2PayloadLiftConstant h U C₀) (non2PayloadGapParameter h U C₀) n m

theorem scalar_nonneg (s n : ℕ) : 0 ≤ scalar h U C₀ s n :=
  menuScalar_nonneg h U s _ _ _ (non2PayloadLiftConstant_nonneg h U C₀) n

theorem row_nonneg (s n m : ℕ) : 0 ≤ row h U C₀ s n m :=
  menuRow_nonneg h U s _ _ (non2PayloadLiftConstant_nonneg h U C₀) n m

theorem row_forward (s : ℕ) (hs : ∀ i, 24 ≤ h i) {n m : ℕ} (hnm : n ≤ m) :
    row h U C₀ s n m = 0 :=
  menuRow_forward h U s _ _ (fun i ↦ by have := hs i; omega) hnm

/-- Every power of a payload moment weight has its order moment. -/
theorem payloadMoment_le (s : ℕ) (i : ι) (N : {N : Subgroup (U i) // N.Normal}) (b q : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        (Nat.card J : ℝ) ^ s * non2PayloadMomentWeight h U C₀ i N J ^ q) ≤
      orderMoment s (b + q * non2PayloadPrefixDegree h U C₀ i N) := by
  cases hc : C₀ i N with
  | none =>
    have hw : ∀ J : Subgroup (Equiv.Perm (Fin b)), non2PayloadMomentWeight h U C₀ i N J = 0 := by
      intro J
      simp only [non2PayloadMomentWeight, hc]
    have hp : non2PayloadPrefixDegree h U C₀ i N = 0 := by
      simp only [non2PayloadPrefixDegree, hc]
    simp only [hw, hp, mul_zero, add_zero]
    rw [orderMoment_eq_fintype_sum]
    cases q with
    | zero => simp only [pow_zero, mul_one, le_refl]
    | succ q =>
      simp only [zero_pow (Nat.succ_ne_zero q), mul_zero, Finset.sum_const_zero]
      positivity
  | some A =>
    simpa [non2PayloadMomentWeight, non2PayloadPrefixDegree, hc,
      Non2OriginalFusionCertificate.momentWeight,
      Non2OriginalFusionCertificate.prefixDegree] using
      OriginalCentralCutFusion.momentWeight_orderMoment_le A.M A.certificate.cut
        A.topAction A.topAction_injective A.topBase A.topBase_surjective s b q

/-- The class form of `payload_direct_orderRecurrence`. -/
theorem payload_classRecurrence (s : ℕ) (hs : ∀ i, 24 ≤ h i)
    (n : ℕ) (hn : ∀ i, 2 * h i ≤ n)
    (F : Set (Subgroup (Equiv.Perm (Fin n))))
    (P : ∀ i, Subgroup (U i × Equiv.Perm (Fin (n - 2 * h i))) → Prop)
    (hP : ∀ i, FusionOrbitNatural (U i) (P i))
    (hcover : ∀ H ∈ F, ∃ i, H ∈ FusionCanonicalFamily (U i) (hn i) (P i))
    (hexcluded : ∀ i N, C₀ i N = none → ∀ J,
      fusionSurvivingEpiCount (U i) (P i) N J = 0) :
    familyClassSum s F / classBenchmark s n ≤
      scalar h U C₀ s n + ∑ m ∈ Finset.range n, row h U C₀ s n m * classMomentRatio s m := by
  apply menu_classRecurrence h U s n hn (fun i ↦ by have := hs i; omega) F P hP hcover
    (non2PayloadPrefixDegree h U C₀) (non2PayloadLiftConstant h U C₀)
    (non2PayloadGapParameter h U C₀) (fun i N J => non2PayloadMomentWeight h U C₀ i N J)
    (non2PayloadLiftConstant_nonneg h U C₀)
    (fun i N ↦ (non2PayloadGapParameter_pos h U C₀ hs i N).le)
  · intro i N J
    cases hc : C₀ i N with
    | none =>
        simp [hexcluded i N hc J, non2PayloadLiftConstant, non2PayloadMomentWeight, hc]
    | some A =>
        simpa [non2PayloadPrefixDegree, non2PayloadLiftConstant,
          non2PayloadGapParameter, non2PayloadMomentWeight, hc] using
          A.certificate.fusionSurvivingEpiCount_le
            (U i) N A.base A.base_surjective A.moduleChart (P i) J
  · intro i N q
    exact payloadMoment_le h U C₀ s i N (n - 2 * h i) q

theorem row_decay (s : ℕ) (hs : ∀ i, 24 ≤ h i) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ m ∈ Finset.range n, row h U C₀ s n m ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  menuRow_decay h U s _ _ (fun i ↦ by have := hs i; omega)
    (non2PayloadLiftConstant_nonneg h U C₀) (non2PayloadGapParameter_pos h U C₀ hs)

theorem scalar_decay (s : ℕ) (hs : ∀ i, 24 ≤ h i)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      scalar h U C₀ s n ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  menuScalar_decay h U s hcoarse _ _ _ (non2PayloadLiftConstant_nonneg h U C₀)
    (non2PayloadGapParameter_pos h U C₀ hs)

end Menu

open Non2UnipotentPrefixFiniteMenu

/-! ### The physical `E7` owner -/

section E7

variable (hTracey : TraceyBinaryFormulaInput) (hExceptional : TraceyBinaryExceptionalThreeInput)

def e7Scalar (s n : ℕ) : ℝ :=
  scalar pairCount sourceAction (fun i N => some (axisPayload hTracey hExceptional i N)) s n

def e7Row (s n m : ℕ) : ℝ :=
  row pairCount sourceAction (fun i N => some (axisPayload hTracey hExceptional i N)) s n m

/-- The class ratio of the physical `E7` owner. -/
def e7ClassRatio (s n : ℕ) : ℝ :=
  familyClassSum s (E7UPOwnedPhysical hTracey hExceptional n) / classBenchmark s n

/-- The class form of `e7_orderRecurrence`. -/
theorem e7_classRecurrence (s n : ℕ) (hn : 512 ≤ n) :
    e7ClassRatio hTracey hExceptional s n ≤ e7Scalar hTracey hExceptional s n +
      ∑ m ∈ Finset.range n, e7Row hTracey hExceptional s n m * classMomentRatio s m := by
  apply payload_classRecurrence pairCount sourceAction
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

theorem e7Scalar_nonneg (s n : ℕ) : 0 ≤ e7Scalar hTracey hExceptional s n :=
  scalar_nonneg _ _ _ s n

theorem e7Row_nonneg (s n m : ℕ) : 0 ≤ e7Row hTracey hExceptional s n m :=
  row_nonneg _ _ _ s n m

theorem e7Row_forward (s : ℕ) {n m : ℕ} (hnm : n ≤ m) : e7Row hTracey hExceptional s n m = 0 := by
  unfold e7Row
  exact row_forward pairCount sourceAction (fun i N => some (axisPayload hTracey hExceptional i N))
    s (fun i => PairCountLabel.pairCount_ge_24 i.1) hnm

theorem e7Row_decay (s : ℕ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ m ∈ Finset.range n, e7Row hTracey hExceptional s n m ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  row_decay _ _ _ s (fun i => PairCountLabel.pairCount_ge_24 i.1)

theorem e7Scalar_decay (s : ℕ) (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      e7Scalar hTracey hExceptional s n ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  scalar_decay _ _ _ s (fun i => PairCountLabel.pairCount_ge_24 i.1) hcoarse

end E7

/-! ### The residual pair menu -/

section PairMenu

variable (hTracey : TraceyBinaryFormulaInput) (hExceptional : TraceyBinaryExceptionalThreeInput)

abbrev pairWidth : PreE7ResidualPairCountLabel → ℕ := PreE7ResidualPairCountLabel.pairCount

def pairPayload (i : PreE7PairMenuIndex pairWidth)
    (N : {N : Subgroup (preE7PairMenuAction pairWidth i) // N.Normal}) :
    Option (Non2OriginalFusionAxisPayload (preE7PairMenuHalfWidth pairWidth i)
      (preE7PairMenuAction pairWidth i) N) :=
  some (preE7PairMenuAxisPayload pairWidth hTracey hExceptional
    PreE7ResidualPairCountLabel.pairCount_ge_24 PreE7ResidualPairCountLabel.pairCount_even i N)

def pairScalar (s n : ℕ) : ℝ :=
  scalar (preE7PairMenuHalfWidth pairWidth) (preE7PairMenuAction pairWidth)
    (pairPayload hTracey hExceptional) s n

def pairRow (s n m : ℕ) : ℝ :=
  row (preE7PairMenuHalfWidth pairWidth) (preE7PairMenuAction pairWidth)
    (pairPayload hTracey hExceptional) s n m

/-- The class ratio of the residual pair menu. -/
def pairClassRatio (s n : ℕ) : ℝ :=
  familyClassSum s (PreE7PairMenuPhysical pairWidth n) / classBenchmark s n

/-- The class form of `pairMenu_orderRecurrence` for the residual pair menu. -/
theorem pair_classRecurrence (s n : ℕ) (hn : 6144 ≤ n) :
    pairClassRatio s n ≤ pairScalar hTracey hExceptional s n +
      ∑ m ∈ Finset.range n, pairRow hTracey hExceptional s n m * classMomentRatio s m := by
  have hw : ∀ i : PreE7PairMenuIndex pairWidth, 2 * preE7PairMenuHalfWidth pairWidth i ≤ n :=
    fun i => (PreE7ResidualPairCountLabel.sourceDegree_le_6144 i.1).trans hn
  apply payload_classRecurrence (preE7PairMenuHalfWidth pairWidth) (preE7PairMenuAction pairWidth)
    (pairPayload hTracey hExceptional) s
    (fun i => PreE7ResidualPairCountLabel.pairCount_ge_24 i.1) n hw
    (PreE7PairMenuPhysical pairWidth n)
    (fun i => preE7Predicate (2 * preE7PairMenuHalfWidth pairWidth i) i.2.1
      (n - 2 * preE7PairMenuHalfWidth pairWidth i))
  · intro i
    exact preE7Predicate_natural (2 * preE7PairMenuHalfWidth pairWidth i) i.2.1
      (n - 2 * preE7PairMenuHalfWidth pairWidth i)
  · intro H hH
    rcases hH with ⟨i, hi, hH⟩
    exact ⟨i, hH⟩
  · intro i N hnone J
    simp [pairPayload] at hnone

theorem pairScalar_nonneg (s n : ℕ) : 0 ≤ pairScalar hTracey hExceptional s n :=
  scalar_nonneg _ _ _ s n

theorem pairRow_nonneg (s n m : ℕ) : 0 ≤ pairRow hTracey hExceptional s n m :=
  row_nonneg _ _ _ s n m

theorem pairRow_forward (s : ℕ) {n m : ℕ} (hnm : n ≤ m) :
    pairRow hTracey hExceptional s n m = 0 := by
  unfold pairRow
  exact row_forward (preE7PairMenuHalfWidth pairWidth) (preE7PairMenuAction pairWidth)
    (pairPayload hTracey hExceptional) s
    (fun i => PreE7ResidualPairCountLabel.pairCount_ge_24 i.1) hnm

theorem pairRow_decay (s : ℕ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ m ∈ Finset.range n, pairRow hTracey hExceptional s n m ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  row_decay _ _ _ s (fun i => PreE7ResidualPairCountLabel.pairCount_ge_24 i.1)

theorem pairScalar_decay (s : ℕ)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      pairScalar hTracey hExceptional s n ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  scalar_decay _ _ _ s (fun i => PreE7ResidualPairCountLabel.pairCount_ge_24 i.1) hcoarse

end PairMenu

end SymmetricSubgroupAsymptotics.PayloadClassSums

end
