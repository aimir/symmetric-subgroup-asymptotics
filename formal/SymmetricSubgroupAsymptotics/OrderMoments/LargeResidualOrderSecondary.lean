import SymmetricSubgroupAsymptotics.OrderMoments.LargeResidualSns2Rows

/-!
# The weighted secondary rows of the large residual sector

The tail and exceptional rows of the weighted catalogue split into the rows of the `SNS2`
entries and the rest (`weightedSecondaryError_split`).

Outside `SNS2` every tail slope has the gap of the generic cold row: the entry parameters for
the ordinary and terminal entries, and the certificates for `B6` and `Y1`. The tail coefficients
have a menu mass bound, and the exceptional scalars decay and vanish above width `12288`
(`largeResidual_outerSecondary`). The `SNS2` rows are those of `LargeResidualSns2Rows`
(`largeResidual_sns2Secondary`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

open Non2UnipotentPrefixFiniteMenu OrderFrontierClosure

theorem weightedWidthColdKernel_zero (s b w : ℕ) (a α : ℝ) :
    weightedWidthColdKernel s b w 0 a α = 0 := by
  unfold weightedWidthColdKernel
  simp

section Split

variable {ι : ℕ → Type*} [∀ w, Fintype (ι w)]

/-- The secondary error splits along a split of its tail and exceptional rows. -/
theorem weightedSecondaryError_split (s w₀ : ℕ) (T X T₁ X₁ T₂ X₂ : ∀ w, ι w → ℕ → ℝ)
    (A θ θ₁ θ₂ : ∀ w, ι w → ℝ)
    (hT : ∀ w i b, weightedWidthColdKernel s b w (T w i b) (A w i) (θ w i) =
      weightedWidthColdKernel s b w (T₁ w i b) (A w i) (θ₁ w i) +
        weightedWidthColdKernel s b w (T₂ w i b) (A w i) (θ₂ w i))
    (hX : ∀ w i b, X w i b = X₁ w i b + X₂ w i b) (n : ℕ) :
    weightedSecondaryError s w₀ T X A θ n =
      weightedSecondaryError s w₀ T₁ X₁ A θ₁ n + weightedSecondaryError s w₀ T₂ X₂ A θ₂ n := by
  have hrow : ∀ b, weightedGrowingColdRow s w₀ T A θ n b =
      weightedGrowingColdRow s w₀ T₁ A θ₁ n b + weightedGrowingColdRow s w₀ T₂ A θ₂ n b := by
    intro b
    unfold weightedGrowingColdRow
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs
    · unfold weightedGrowingColdWidthSum
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => hT w i b
    · ring
  have hexc : growingQuotientExceptionalTotal w₀ X n =
      growingQuotientExceptionalTotal w₀ X₁ n + growingQuotientExceptionalTotal w₀ X₂ n := by
    unfold growingQuotientExceptionalTotal
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hX w i (n - w)
  unfold weightedSecondaryError
  simp only [hrow, add_mul, Finset.sum_add_distrib, hexc]
  ring

end Split

/-- A sum over the weighted catalogue of a function supported on the `SNS2` entries is a sum
over the `SNS2` menu, whose widths are at least five. -/
theorem sum_largeResidual_sns2 {n w₀ : ℕ} (hw₀ : w₀ ≤ 5)
    (f : ∀ w, PreE7LargeResidualOrderIndex w → ℝ)
    (hf : ∀ w (j : PreE7LargeResidualOrderIndex w), (∀ m, j ≠ .sns2 m) → f w j = 0) :
    ∑ w ∈ Finset.Ico w₀ (n + 1), ∑ j, f w j =
      ∑ w ∈ Finset.Ico 5 (n + 1), ∑ m : PreE7Sns2MenuIndex w, f w (.sns2 m) := by
  have hinner : ∀ w, ∑ j, f w j = ∑ m : PreE7Sns2MenuIndex w, f w (.sns2 m) := by
    intro w
    symm
    exact Fintype.sum_of_injective (fun m => PreE7LargeResidualOrderIndex.sns2 m)
      (fun a b h => PreE7LargeResidualOrderIndex.sns2.inj h) _ _
      (fun j hj => hf w j (fun m hm => hj ⟨m, hm.symm⟩)) (fun m => rfl)
  simp only [hinner]
  symm
  apply Finset.sum_subset
  · intro w hw
    simp only [Finset.mem_Ico] at hw ⊢
    omega
  · intro w hw hnot
    simp only [Finset.mem_Ico] at hw hnot
    apply Finset.sum_eq_zero
    intro m _
    have := (preE7Sns2MenuCertificate m).width_lower
    omega

section Rows

variable (lit : PreE7CharacterLiterature) (Residual : PreE7LargeResidualTerminalData)

/-! ### The rows outside `SNS2` -/

/-- The tail coefficient outside the `SNS2` entries, without the factor `|U|^s`. -/
def largeResidualOuterBaseT (w : ℕ) (j : PreE7LargeResidualOrderIndex w) (b : ℕ) : ℝ :=
  match j with
  | .sns2 _ => 0
  | _ => largeResidualT lit Residual w j b

def largeResidualOuterT (s w : ℕ) (j : PreE7LargeResidualOrderIndex w) (b : ℕ) : ℝ :=
  (Nat.card (preE7LargeResidualOrderAction w j) : ℝ) ^ s *
    largeResidualOuterBaseT lit Residual w j b

def largeResidualOuterX (s w : ℕ) (j : PreE7LargeResidualOrderIndex w) (b : ℕ) : ℝ :=
  match j with
  | .sns2 _ => 0
  | _ => largeResidualX lit Residual s w j b

def largeResidualOuterTheta (w : ℕ) (j : PreE7LargeResidualOrderIndex w) : ℝ :=
  match j with
  | .sns2 _ => 0
  | _ => largeResidualTheta Residual w j

/-- The tail coefficient of the `SNS2` entries. -/
def largeResidualSns2T (s w : ℕ) (j : PreE7LargeResidualOrderIndex w) (b : ℕ) : ℝ :=
  match j with
  | .sns2 _ => largeResidualOrderT lit Residual s w j b
  | _ => 0

def largeResidualSns2X (s w : ℕ) (j : PreE7LargeResidualOrderIndex w) (b : ℕ) : ℝ :=
  match j with
  | .sns2 _ => largeResidualX lit Residual s w j b
  | _ => 0

theorem largeResidual_secondary_split (s n : ℕ) :
    weightedSecondaryError s 3 (largeResidualOrderT lit Residual s)
        (largeResidualX lit Residual s) largeResidualA (largeResidualTheta Residual) n =
      weightedSecondaryError s 3 (largeResidualOuterT lit Residual s)
          (largeResidualOuterX lit Residual s) largeResidualA
          (largeResidualOuterTheta Residual) n +
        weightedSecondaryError s 3 (largeResidualSns2T lit Residual s)
          (largeResidualSns2X lit Residual s) largeResidualA (largeResidualTheta Residual) n := by
  apply weightedSecondaryError_split
  · intro w j b
    cases j with
    | sns2 m =>
        change _ = weightedWidthColdKernel s b w (_ * 0) _ 0 + _
        rw [mul_zero, weightedWidthColdKernel_zero, zero_add]
        rfl
    | ordinary a =>
        change _ = _ + weightedWidthColdKernel s b w 0 _ _
        rw [weightedWidthColdKernel_zero, add_zero]
        rfl
    | b6 a =>
        change _ = _ + weightedWidthColdKernel s b w 0 _ _
        rw [weightedWidthColdKernel_zero, add_zero]
        rfl
    | y1 a =>
        change _ = _ + weightedWidthColdKernel s b w 0 _ _
        rw [weightedWidthColdKernel_zero, add_zero]
        rfl
    | terminal t =>
        change _ = _ + weightedWidthColdKernel s b w 0 _ _
        rw [weightedWidthColdKernel_zero, add_zero]
        rfl
  · intro w j b
    cases j with
    | sns2 m => exact (zero_add _).symm
    | ordinary a => exact (add_zero _).symm
    | b6 a => exact (add_zero _).symm
    | y1 a => exact (add_zero _).symm
    | terminal t => exact (add_zero _).symm

theorem largeResidualOuterBaseT_nonneg (w : ℕ) (j : PreE7LargeResidualOrderIndex w) (b : ℕ) :
    0 ≤ largeResidualOuterBaseT lit Residual w j b := by
  cases j with
  | sns2 m => exact le_rfl
  | ordinary a => exact largeResidualT_nonneg lit Residual w (.ordinary a) b
  | b6 a => exact largeResidualT_nonneg lit Residual w (.b6 a) b
  | y1 a => exact largeResidualT_nonneg lit Residual w (.y1 a) b
  | terminal t => exact largeResidualT_nonneg lit Residual w (.terminal t) b

theorem largeResidualOuter_growth (w : ℕ) (j : PreE7LargeResidualOrderIndex w) :
    MenuRowGrowth 12288 w (largeResidualOuterBaseT lit Residual w j) := by
  cases j with
  | sns2 m => exact menuRowGrowth_zero 12288 w
  | ordinary a =>
      rcases (preE7OrderOwnedPackage a).base.tail_total_growth with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  | b6 a =>
      have hw := preE7B6Menu_width (preE7B6OwnedMenuIndex a)
      exact menuRowGrowth_of_polynomial (by omega)
        (preE7B6MenuCertificate lit (preE7B6OwnedMenuIndex a)).coldConstant 1
        (preE7B6MenuCertificate lit (preE7B6OwnedMenuIndex a)).coldConstant_nonneg
        (fun b => le_of_eq (by
          change (preE7B6MenuCertificate lit (preE7B6OwnedMenuIndex a)).coldConstant *
            (1 + (b : ℝ)) = _
          ring))
  | y1 a =>
      have hw := preE7Y1Menu_width (preE7Y1OwnedMenuIndex a)
      exact menuRowGrowth_of_polynomial (by omega)
        (preE7Y1MenuCertificate lit (preE7Y1OwnedMenuIndex a)).coldConstant 1
        (preE7Y1MenuCertificate lit (preE7Y1OwnedMenuIndex a)).coldConstant_nonneg
        (fun b => le_of_eq (by
          change (preE7Y1MenuCertificate lit (preE7Y1OwnedMenuIndex a)).coldConstant *
            (1 + (b : ℝ)) = _
          ring))
  | terminal t =>
      exact (terminalRow_growth (Residual w t)).mono (by norm_num)
        (terminalRowT_le_D (Residual w t))

include lit in
theorem largeResidualOuter_gap (w : ℕ) (j : PreE7LargeResidualOrderIndex w) :
    largeResidualOuterTheta Residual w j ≤
      (halfDegree w : ℝ) / 4 - preE7CharacterRho * w / 4 := by
  cases j with
  | sns2 m =>
      exact (preE7EmptyCell_entryParameters (preE7NonPairAction_width_three_le m.1)).tail_gap
  | ordinary a => exact (preE7OrderOwnedPackage a).base.parameters.tail_gap
  | b6 a => exact (preE7B6MenuCertificate lit (preE7B6OwnedMenuIndex a)).cold_gap
  | y1 a => exact (preE7Y1MenuCertificate lit (preE7Y1OwnedMenuIndex a)).cold_gap
  | terminal t => exact (terminalRow_entryParameters (Residual w t)).tail_gap

/-- The exceptional scalar of an entry outside `SNS2` decays. -/
noncomputable def largeResidualOuter_exceptional (s : ℕ)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) (w : ℕ)
    (j : PreE7LargeResidualOrderIndex w) :
    ExponentialScalarBound (largeResidualOuterX lit Residual s w j) :=
  match j with
  | .ordinary a => (preE7OrderOwnedPackage a).exceptional s hcoarse
  | .b6 a => (preE7B6MenuCertificate lit (preE7B6OwnedMenuIndex a)).orderExceptional_decay
      hcoarse s
  | .y1 a => (preE7Y1MenuCertificate lit (preE7Y1OwnedMenuIndex a)).orderExceptional_decay
      hcoarse s
  | .sns2 _ => zeroExponentialScalarBound
  | .terminal t => terminalRow_exceptional (Residual w t) s hcoarse

theorem largeResidualOuter_exceptional_support (s w : ℕ) (j : PreE7LargeResidualOrderIndex w)
    (hw : 12288 < w) : largeResidualOuterX lit Residual s w j = 0 := by
  cases j with
  | sns2 m => rfl
  | ordinary a =>
      rcases (preE7OrderOwnedPackage a).exceptional_support with h | h
      · exact h s
      · omega
  | b6 a =>
      have := preE7B6Menu_width (preE7B6OwnedMenuIndex a)
      omega
  | y1 a =>
      have := preE7Y1Menu_width (preE7Y1OwnedMenuIndex a)
      omega
  | terminal t =>
      rcases terminalRow_exceptional_support (Residual w t) s with h | h
      · exact h
      · omega

/-- The secondary rows outside `SNS2` decay. -/
noncomputable def largeResidual_outerSecondary (s : ℕ)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (hLMM : LucchiniMenegazzoMorigiTransitiveCountInput) :
    OrderForwardEstimate s (weightedSecondaryError s 3 (largeResidualOuterT lit Residual s)
      (largeResidualOuterX lit Residual s) largeResidualA (largeResidualOuterTheta Residual)) :=
  weightedSecondary_orderForwardEstimate s (ρ := preE7CharacterRho) 3 _ _ _ _
    (by norm_num [preE7CharacterRho]) (by norm_num [preE7CharacterRho]) (by omega)
    (fun w j b => mul_nonneg (by positivity) (largeResidualOuterBaseT_nonneg lit Residual w j b))
    largeResidualA_pos (largeResidualOuter_gap lit Residual)
    (growingMenuMassBound_pow_card (by omega) preE7LargeResidualOrderAction
      (largeResidualOuterBaseT lit Residual) largeResidualA s
      (largeResidualOuterBaseT_nonneg lit Residual) largeResidualA_pos
      (growingMenuMassBound_of_subquadraticLinearLogSquared (by omega) _ _
        (largeResidualOuterBaseT_nonneg lit Residual) largeResidualA_one_le
        (preE7LargeResidualOrderIndex_subquadratic hLMM)
        (subquadraticNumeratorBound_of_rowGrowth 12288 _ (largeResidualOuter_growth lit Residual))))
    (exponentialScalarBound_growingQuotientExceptionalTotal 3 12288
      (largeResidualOuterX lit Residual s) (largeResidualOuter_exceptional lit Residual s hcoarse)
      (largeResidualOuter_exceptional_support lit Residual s))

/-! ### The `SNS2` rows -/

theorem largeResidual_sns2Secondary_eq (s n : ℕ) :
    weightedSecondaryError s 3 (largeResidualSns2T lit Residual s)
        (largeResidualSns2X lit Residual s) largeResidualA (largeResidualTheta Residual) n =
      (∑ b ∈ Finset.range n, weightedGrowingColdRow s 5 (sns2OrderT s)
          (fun w m => preE7Sns2MenuNormalizer (w := w) m)
          (fun w m => preE7Sns2MenuSlope (w := w) m) n b * orderMomentRatio s b) +
        growingQuotientExceptionalTotal 5 (sns2OrderX s) n := by
  unfold weightedSecondaryError
  rw [weightedGrowingColdRow_weighted_sum s 3 (by omega) _ _ _ (orderMomentRatio s) n,
    weightedGrowingColdRow_weighted_sum s 5 (by omega) _ _ _ (orderMomentRatio s) n]
  congr 1
  · unfold weightedGrowingColdWidthSum
    simp only [Finset.sum_mul]
    exact sum_largeResidual_sns2 (by norm_num)
      (fun w j => weightedWidthColdKernel s (n - w) w (largeResidualSns2T lit Residual s w j (n - w))
        (largeResidualA w j) (largeResidualTheta Residual w j) * orderMomentRatio s (n - w))
      (fun w j hj => by
        cases j with
        | sns2 m => exact absurd rfl (hj m)
        | ordinary a =>
            change weightedWidthColdKernel s (n - w) w 0 _ _ * _ = 0
            rw [weightedWidthColdKernel_zero, zero_mul]
        | b6 a =>
            change weightedWidthColdKernel s (n - w) w 0 _ _ * _ = 0
            rw [weightedWidthColdKernel_zero, zero_mul]
        | y1 a =>
            change weightedWidthColdKernel s (n - w) w 0 _ _ * _ = 0
            rw [weightedWidthColdKernel_zero, zero_mul]
        | terminal t =>
            change weightedWidthColdKernel s (n - w) w 0 _ _ * _ = 0
            rw [weightedWidthColdKernel_zero, zero_mul])
  · unfold growingQuotientExceptionalTotal
    exact sum_largeResidual_sns2 (by norm_num)
      (fun w j => largeResidualSns2X lit Residual s w j (n - w))
      (fun w j hj => by
        cases j with
        | sns2 m => exact absurd rfl (hj m)
        | ordinary a => rfl
        | b6 a => rfl
        | y1 a => rfl
        | terminal t => rfl)

/-- The secondary rows of the `SNS2` entries decay. -/
noncomputable def largeResidual_sns2Secondary (s : ℕ)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (hmass : PreE7Sns2NormalizedMenuMassBound) :
    OrderForwardEstimate s (weightedSecondaryError s 3 (largeResidualSns2T lit Residual s)
      (largeResidualSns2X lit Residual s) largeResidualA (largeResidualTheta Residual)) :=
  OrderForwardEstimate.of_le
    (OrderForwardEstimate.add (sns2OrderCold_orderForwardEstimate s hmass)
      (ExponentialScalarBound.toOrderForwardEstimate s
        (sns2OrderHot_exponentialScalarBound s hcoarse hmass)))
    0 (fun n _ => le_of_eq (largeResidual_sns2Secondary_eq lit Residual s n))

/-- All secondary rows of the weighted catalogue decay. -/
noncomputable def largeResidual_secondary (s : ℕ)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (hLMM : LucchiniMenegazzoMorigiTransitiveCountInput)
    (hmass : PreE7Sns2NormalizedMenuMassBound) :
    OrderForwardEstimate s (weightedSecondaryError s 3 (largeResidualOrderT lit Residual s)
      (largeResidualX lit Residual s) largeResidualA (largeResidualTheta Residual)) :=
  OrderForwardEstimate.of_le
    (OrderForwardEstimate.add (largeResidual_outerSecondary lit Residual s hcoarse hLMM)
      (largeResidual_sns2Secondary lit Residual s hcoarse hmass))
    0 (fun n _ => le_of_eq (largeResidual_secondary_split lit Residual s n))

end Rows

end SymmetricSubgroupAsymptotics.OrderMoments

end
