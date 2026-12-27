module

public import SymmetricSubgroupAsymptotics.OrderMoments.GrowingQuotientOrderEstimate
public import SymmetricSubgroupAsymptotics.Nonbinary.GrowingQuotientSecondaryForwardEstimate

@[expose] public section

/-!
# Growing quotients with additive tails and exceptional scalars, weighted by order

The weighted form of `GrowingQuotientAdditiveExceptional` and
`GrowingQuotientSecondaryForwardEstimate`. A local cell has the comparator rows of
`GrowingQuotientOrderEstimate`, a cold row for a source-independent additive tail, and an
exceptional scalar for an estimate that is valid only after summing over the sources.

The additive tail `T 2^{θ b}` of a complete-source envelope is summed against the weight `|J|^s`
and gives `T 2^{θ b}` times the order moment of degree `b`. The tail row is therefore the
weighted width cold kernel with exponent `θ`
(`fusionPhysical_growingQuotient_additiveTail_orderKernel_bound`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

open OrderFrontierClosure

/-! ### The local kernel bound -/

/-- The weighted form of `fusionPhysical_growingQuotient_additiveTail_kernel_bound`. -/
theorem fusionPhysical_growingQuotient_additiveTail_orderKernel_bound
    {R : Type*} [Group R] [Finite R] {w v b : ℕ}
    (U : Subgroup (Equiv.Perm (Fin w)))
    (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop) (hP : FusionOrbitNatural U P) (s : ℕ)
    (ρR : R →* Equiv.Perm (Fin v)) (hρR : Function.Injective ρR)
    (D T η θ δ c : ℝ) (hD : 0 ≤ D) (hT : 0 ≤ T)
    (henvelope : ∀ J, fusionCompleteSourceSum U P J ≤
      (D * (2 : ℝ) ^ (η * b)) * completeQuotientWeight (R := R) J +
        T * (2 : ℝ) ^ (θ * b)) :
    (∑ᶠ K : FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P), (Nat.card K.1 : ℝ) ^ s) /
        weightedBenchmark s (b + w) ≤
      (Nat.card U : ℝ) ^ s *
        (growingQuotientHotKernel (orderMoment s) b w v D
            (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) η δ c +
          weightedWidthColdKernel s b w D
            (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) (η + c) *
            orderMomentRatio s b +
          weightedWidthColdKernel s b w T
            (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) θ *
            orderMomentRatio s b) := by
  let q := growingQuotientMoment δ (v : ℝ) (b : ℝ)
  let A : ℝ := Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w))))
  let t := growingQuotientThreshold c b
  let D' : ℝ := D * (2 : ℝ) ^ (η * b)
  let T' : ℝ := T * (2 : ℝ) ^ (θ * b)
  have hA : 0 < A := by
    dsimp [A]
    exact_mod_cast (Nat.card_pos (α := Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))))
  have hq : 1 ≤ q := growingQuotientMoment_pos δ (v : ℝ) (b : ℝ)
  have hD' : 0 ≤ D' := mul_nonneg hD (by positivity)
  have hT' : 0 ≤ T' := mul_nonneg hT (by positivity)
  have ht : 0 < t := growingQuotientThreshold_pos c b
  have hmain := weighted_hot_cold_sum_le
    (fun J : Subgroup (Equiv.Perm (Fin b)) => (Nat.card J : ℝ) ^ s)
    (fun J => D' * completeQuotientWeight (R := R) J) (completeQuotientWeight (R := R))
    (fun _ => by positivity) hD' ht (completeQuotientWeight_nonneg (R := R)) (fun _ => le_rfl) hq
    (completeQuotientWeight_orderMoment_le ρR hρR s b q)
  rw [← orderMoment_eq_fintype_sum] at hmain
  have hsum : (∑ J : Subgroup (Equiv.Perm (Fin b)),
      (Nat.card J : ℝ) ^ s * fusionCompleteSourceSum U P J) ≤
      (D' / t ^ (q - 1) * orderMoment s (b + q * v) + orderMoment s b * D' * t) +
        orderMoment s b * T' := by
    calc
      _ ≤ ∑ J : Subgroup (Equiv.Perm (Fin b)),
          ((Nat.card J : ℝ) ^ s * (D' * completeQuotientWeight (R := R) J) +
            (Nat.card J : ℝ) ^ s * T') := by
        apply Finset.sum_le_sum
        intro J _
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (henvelope J) (by positivity)
      _ = (∑ J : Subgroup (Equiv.Perm (Fin b)),
            (Nat.card J : ℝ) ^ s * (D' * completeQuotientWeight (R := R) J)) +
          orderMoment s b * T' := by
        rw [Finset.sum_add_distrib, orderMoment_eq_fintype_sum, Finset.sum_mul]
      _ ≤ _ := add_le_add_left hmain _
  have hbound := fusionPhysical_summedSource_orderSum U P hP s _ hsum
  have hm : 0 ≤ orderMoment s (b + q * v) := by
    rw [orderMoment_eq_fintype_sum]
    positivity
  have hhot : weightedQuotientNormalizedPointing s b w A *
      (D' / t ^ (q - 1) * orderMoment s (b + q * v)) ≤
      growingQuotientHotKernel (orderMoment s) b w v D A η δ c := by
    rw [← growingQuotient_hot_identity]
    apply mul_le_mul_of_nonneg_right (weightedQuotientNormalizedPointing_le s b w hA)
    positivity
  have hb := ne_of_gt (weightedBenchmark_pos s b)
  have hcold : weightedQuotientNormalizedPointing s b w A *
      (orderMoment s b * D' * t) =
      weightedWidthColdKernel s b w D A (η + c) * orderMomentRatio s b := by
    unfold weightedQuotientNormalizedPointing weightedWidthColdKernel weightedWidthPointingRatio
      orderMomentRatio
    have hp : (2 : ℝ) ^ (η * b) * (2 : ℝ) ^ (c * b) = (2 : ℝ) ^ ((η + c) * b) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rw [show orderMoment s b * D' * t =
      orderMoment s b * D * ((2 : ℝ) ^ (η * b) * (2 : ℝ) ^ (c * b)) by
        dsimp [D', t, growingQuotientThreshold]; ring, hp]
    field_simp
  have htail : weightedQuotientNormalizedPointing s b w A * (orderMoment s b * T') =
      weightedWidthColdKernel s b w T A θ * orderMomentRatio s b := by
    unfold weightedQuotientNormalizedPointing weightedWidthColdKernel weightedWidthPointingRatio
      orderMomentRatio
    dsimp [T']
    field_simp
  change _ ≤ (Nat.card U : ℝ) ^ s * (growingQuotientHotKernel (orderMoment s) b w v D A η δ c +
    weightedWidthColdKernel s b w D A (η + c) * orderMomentRatio s b +
    weightedWidthColdKernel s b w T A θ * orderMomentRatio s b)
  refine hbound.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add ?_ hcold.le) htail.le
  simpa only [q, growingQuotientGraphDegree] using hhot

/-! ### Exceptional scalars -/

/-- A decaying scalar is a forward estimate with no row. -/
def ExponentialScalarBound.toOrderForwardEstimate (s : ℕ) {S : ℕ → ℝ}
    (E : ExponentialScalarBound S) : OrderForwardEstimate s S where
  scalar := S
  kernel := fun _ _ => 0
  threshold := E.threshold
  rate := E.rate
  scalarConst := E.constant
  rowConst := 0
  rate_pos := E.rate_pos
  scalarConst_pos := E.constant_pos
  rowConst_nonneg := le_rfl
  kernel_nonneg := by simp
  recurrence := by simp
  scalar_decay := E.bound
  row_decay := by simp

section Menu

variable {ι : ℕ → Type*} [∀ w, Fintype (ι w)]

/-! ### Local and global physical bounds -/

/-- The weighted form of `GrowingQuotientAdditiveExceptionalLocalPhysicalBound`. The
coefficients `D` and `T` carry the factor `|U|^s`. -/
def GrowingQuotientOrderAdditiveLocalPhysicalBound (s w₀ : ℕ)
    (U : ∀ w, ι w → Subgroup (Equiv.Perm (Fin w)))
    (P : ∀ w (i : ι w) b,
      Subgroup (U w i × Equiv.Perm (Fin b)) → Prop)
    (D T X : ∀ w, ι w → ℕ → ℝ) (A : ∀ w, ι w → ℝ)
    (v : ∀ w, ι w → ℕ) (η δ c α θ : ∀ w, ι w → ℝ) : Prop :=
  ∀ n (j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n),
    familyOrderSum s (GrowingQuotientCanonicalFamily w₀ n U P j) / weightedBenchmark s n ≤
      (growingQuotientHotKernel (orderMoment s)
          (n - j.1.1) j.1.1 (v j.1.1 j.2)
          (D j.1.1 j.2 (n - j.1.1)) (A j.1.1 j.2)
          (η j.1.1 j.2) (δ j.1.1 j.2) (c j.1.1 j.2) +
        weightedWidthColdKernel s (n - j.1.1) j.1.1
          (D j.1.1 j.2 (n - j.1.1)) (A j.1.1 j.2)
          (α j.1.1 j.2) * orderMomentRatio s (n - j.1.1) +
        weightedWidthColdKernel s (n - j.1.1) j.1.1
          (T j.1.1 j.2 (n - j.1.1)) (A j.1.1 j.2)
          (θ j.1.1 j.2) * orderMomentRatio s (n - j.1.1)) +
        X j.1.1 j.2 (n - j.1.1)

/-- The tail rows and the exceptional scalar, kept together. The weighted form of
`growingQuotientSecondaryError`. -/
def weightedSecondaryError (s w₀ : ℕ) (T X : ∀ w, ι w → ℕ → ℝ)
    (A θ : ∀ w, ι w → ℝ) (n : ℕ) : ℝ :=
  (∑ b ∈ Finset.range n,
      weightedGrowingColdRow s w₀ T A θ n b * orderMomentRatio s b) +
    growingQuotientExceptionalTotal w₀ X n

/-- The weighted form of `GrowingQuotientAdditiveExceptionalPhysicalBound`. -/
def GrowingQuotientOrderAdditivePhysicalBound (s : ℕ) (error : ℕ → ℝ) (w₀ : ℕ)
    (D T X : ∀ w, ι w → ℕ → ℝ) (A : ∀ w, ι w → ℝ)
    (v : ∀ w, ι w → ℕ) (η δ c α θ : ∀ w, ι w → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop,
    error n ≤
      (growingQuotientHotTotal (orderMoment s) w₀ n D A v η δ c +
        ∑ b ∈ Finset.range n,
          weightedGrowingColdRow s w₀ D A α n b * orderMomentRatio s b) +
      weightedSecondaryError s w₀ T X A θ n

private theorem sum_Ico_subtype_order {w₀ n : ℕ} (f : ℕ → ℝ) :
    (∑ w : {w : ℕ // w ∈ Finset.Ico w₀ (n + 1)}, f w.1) =
      ∑ w ∈ Finset.Ico w₀ (n + 1), f w :=
  (Finset.sum_subtype (Finset.Ico w₀ (n + 1)) (fun _ => Iff.rfl) f).symm

/-- The weighted form of `growingQuotientAdditiveExceptionalPhysicalBound_of_local`. -/
theorem growingQuotientOrderAdditivePhysicalBound_of_local (s : ℕ)
    (error : ℕ → ℝ) (w₀ : ℕ) (hw₀ : 1 ≤ w₀)
    (F : ∀ n, Set (Subgroup (Equiv.Perm (Fin n))))
    (U : ∀ w, ι w → Subgroup (Equiv.Perm (Fin w)))
    (P : ∀ w (i : ι w) b,
      Subgroup (U w i × Equiv.Perm (Fin b)) → Prop)
    (D T X : ∀ w, ι w → ℕ → ℝ) (A : ∀ w, ι w → ℝ)
    (v : ∀ w, ι w → ℕ) (η δ c α θ : ∀ w, ι w → ℝ)
    (herror : ∀ᶠ n : ℕ in atTop,
      error n ≤ familyOrderSum s (F n) / weightedBenchmark s n)
    (hcover : ∀ n H, H ∈ F n →
      ∃ j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n,
        H ∈ GrowingQuotientCanonicalFamily w₀ n U P j)
    (hlocal : GrowingQuotientOrderAdditiveLocalPhysicalBound s w₀ U P D T X A v η δ c α θ) :
    GrowingQuotientOrderAdditivePhysicalBound s error w₀ D T X A v η δ c α θ := by
  filter_upwards [herror] with n herrorn
  have hsum := familyOrderSum_union_le s (F n)
    (fun j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n =>
      GrowingQuotientCanonicalFamily w₀ n U P j) (hcover n)
  apply herrorn.trans
  calc
    familyOrderSum s (F n) / weightedBenchmark s n ≤
        (∑ j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n,
          familyOrderSum s (GrowingQuotientCanonicalFamily w₀ n U P j)) /
            weightedBenchmark s n :=
      div_le_div_of_nonneg_right hsum (weightedBenchmark_pos s n).le
    _ = ∑ j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n,
        familyOrderSum s (GrowingQuotientCanonicalFamily w₀ n U P j) /
          weightedBenchmark s n := Finset.sum_div _ _ _
    _ ≤ ∑ j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n,
        ((growingQuotientHotKernel (orderMoment s)
            (n - j.1.1) j.1.1 (v j.1.1 j.2)
            (D j.1.1 j.2 (n - j.1.1)) (A j.1.1 j.2)
            (η j.1.1 j.2) (δ j.1.1 j.2) (c j.1.1 j.2) +
          weightedWidthColdKernel s (n - j.1.1) j.1.1
            (D j.1.1 j.2 (n - j.1.1)) (A j.1.1 j.2)
            (α j.1.1 j.2) * orderMomentRatio s (n - j.1.1) +
          weightedWidthColdKernel s (n - j.1.1) j.1.1
            (T j.1.1 j.2 (n - j.1.1)) (A j.1.1 j.2)
            (θ j.1.1 j.2) * orderMomentRatio s (n - j.1.1)) +
          X j.1.1 j.2 (n - j.1.1)) :=
      Finset.sum_le_sum (fun j _ => hlocal n j)
    _ = (growingQuotientHotTotal (orderMoment s) w₀ n D A v η δ c +
        ∑ b ∈ Finset.range n,
          weightedGrowingColdRow s w₀ D A α n b * orderMomentRatio s b) +
        weightedSecondaryError s w₀ T X A θ n := by
      unfold weightedSecondaryError
      simp only [Finset.sum_add_distrib]
      rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sigma]
      rw [weightedGrowingColdRow_weighted_sum s w₀ hw₀ D A α (orderMomentRatio s) n,
        weightedGrowingColdRow_weighted_sum s w₀ hw₀ T A θ (orderMomentRatio s) n]
      let hot : ℕ → ℝ := fun w => ∑ i,
        growingQuotientHotKernel (orderMoment s)
          (n - w) w (v w i) (D w i (n - w)) (A w i)
          (η w i) (δ w i) (c w i)
      let cold : ℕ → ℝ := fun w => (∑ i,
        weightedWidthColdKernel s (n - w) w (D w i (n - w))
          (A w i) (α w i)) * orderMomentRatio s (n - w)
      let tail : ℕ → ℝ := fun w => (∑ i,
        weightedWidthColdKernel s (n - w) w (T w i (n - w))
          (A w i) (θ w i)) * orderMomentRatio s (n - w)
      let exceptional : ℕ → ℝ := fun w => ∑ i, X w i (n - w)
      have hhot := sum_Ico_subtype_order (w₀ := w₀) (n := n) hot
      have hcold := sum_Ico_subtype_order (w₀ := w₀) (n := n) cold
      have htail := sum_Ico_subtype_order (w₀ := w₀) (n := n) tail
      have hexceptional := sum_Ico_subtype_order (w₀ := w₀) (n := n) exceptional
      simp only [hot, cold, tail, exceptional, Finset.sum_mul] at hhot hcold htail hexceptional
      rw [hhot, hcold, htail, hexceptional]
      unfold growingQuotientHotTotal growingQuotientExceptionalTotal weightedGrowingColdWidthSum
      simp only [Finset.sum_mul]
      ring

/-! ### Forward estimates -/

/-- The weighted form of `growingColdOnly_exponentialForwardEstimate`: a cold row alone, with
a gap and a mass bound for its coefficients. -/
noncomputable def weightedColdOnly_orderForwardEstimate (s : ℕ)
    (error : ℕ → ℝ) {ρ : ℝ} (w₀ : ℕ)
    (T : ∀ w, ι w → ℕ → ℝ) (A θ : ∀ w, ι w → ℝ)
    (hρ : 0 < ρ) (hρ8 : ρ ≤ 1 / 8) (hw₀ : 3 ≤ w₀)
    (hT : ∀ w i b, 0 ≤ T w i b) (hA : ∀ w i, 0 < A w i)
    (hgap : ∀ w i, θ w i ≤ (halfDegree w : ℝ) / 4 - ρ * w / 4)
    (hmass : GrowingMenuMassBound w₀ T A)
    (hphysical : ∀ᶠ n : ℕ in atTop,
      error n ≤ ∑ b ∈ Finset.range n,
        weightedGrowingColdRow s w₀ T A θ n b * orderMomentRatio s b) :
    OrderForwardEstimate s error := by
  have hTK : ∀ w i b, 0 ≤ weightedPointingConstant s * T w i b :=
    fun w i b => mul_nonneg (weightedPointingConstant_nonneg s) (hT w i b)
  have hmassK : GrowingMenuMassBound w₀ (fun w i b => weightedPointingConstant s * T w i b) A :=
    growingMenuMassBound_of_le w₀ (by omega) T _ A (weightedPointingConstant s) 0
      (weightedPointingConstant_nonneg s) hT hA (fun w i b => by simp) hmass
  have hcold := growingMenuMass_cold_overhead w₀ _ A hρ hw₀ hTK hA hmassK
  have hratio := eventually_growing_ratio_half hρ
  let N : ℕ := Classical.choose (eventually_atTop.mp hphysical)
  have hN := Classical.choose_spec (eventually_atTop.mp hphysical)
  have hw₀pos : (0 : ℝ) < w₀ := by exact_mod_cast (show 0 < w₀ by omega)
  refine OrderForwardEstimate.ofRow (weightedGrowingColdRow s w₀ T A θ) N
    (fun n b => weightedGrowingColdRow_nonneg s w₀ T A θ hT hA n b) hN
    ⟨2, ρ * w₀ / 8, by norm_num, by positivity, ?_⟩
  filter_upwards [hcold, hratio] with n hcoldn hration
  have hrow := weightedGrowingColdRow_sum_le s w₀ n T A θ hρ hρ8 hw₀ hT hA hgap hcoldn hration
  refine hrow.trans_eq ?_
  congr 2
  ring

/-- The weighted form of `growingQuotientAdditiveExceptional_exponentialForwardEstimate_of_secondary`.
-/
noncomputable def growingQuotientAdditive_orderForwardEstimate_of_secondary (s : ℕ)
    (error : ℕ → ℝ) {ρ : ℝ} (w₀ : ℕ)
    (D T X : ∀ w, ι w → ℕ → ℝ) (A : ∀ w, ι w → ℝ)
    (v : ∀ w, ι w → ℕ) (η δ c α θ : ∀ w, ι w → ℝ)
    (hρ : 0 < ρ) (hρ8 : ρ ≤ 1 / 8) (hw₀ : 3 ≤ w₀)
    (hD : ∀ w i b, 0 ≤ D w i b) (hA : ∀ w i, 0 < A w i)
    (hp : GrowingQuotientParameterBound ρ v η δ c α)
    (hmass : GrowingMenuMassBound w₀ D A)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (hsecondary : OrderForwardEstimate s (weightedSecondaryError s w₀ T X A θ))
    (hphysical : GrowingQuotientOrderAdditivePhysicalBound s error w₀ D T X A v η δ c α θ) :
    OrderForwardEstimate s error := by
  let mainError : ℕ → ℝ := fun n =>
    growingQuotientHotTotal (orderMoment s) w₀ n D A v η δ c +
      ∑ b ∈ Finset.range n,
        weightedGrowingColdRow s w₀ D A α n b * orderMomentRatio s b
  have hmainPhysical : GrowingQuotientOrderPhysicalBound s mainError w₀ D A v η δ c α :=
    Filter.Eventually.of_forall (fun _ => le_rfl)
  let Emain := growingQuotient_orderForwardEstimate s mainError w₀ D A v η δ c α hρ hρ8 hw₀
    hD hA hp hmass hcoarse hmainPhysical
  let E := OrderForwardEstimate.add Emain hsecondary
  let N : ℕ := Classical.choose (eventually_atTop.mp hphysical)
  have hN := Classical.choose_spec (eventually_atTop.mp hphysical)
  exact OrderForwardEstimate.of_le E N (fun n hn => hN n hn)

/-- The secondary estimate when the tail menu has a gap and a mass bound and the exceptional
total decays. The weighted form of the separate tail-menu and exceptional hypotheses of
`growingQuotientAdditiveExceptional_exponentialForwardEstimate`. -/
noncomputable def weightedSecondary_orderForwardEstimate (s : ℕ) {ρ : ℝ} (w₀ : ℕ)
    (T X : ∀ w, ι w → ℕ → ℝ) (A θ : ∀ w, ι w → ℝ)
    (hρ : 0 < ρ) (hρ8 : ρ ≤ 1 / 8) (hw₀ : 3 ≤ w₀)
    (hT : ∀ w i b, 0 ≤ T w i b) (hA : ∀ w i, 0 < A w i)
    (hgap : ∀ w i, θ w i ≤ (halfDegree w : ℝ) / 4 - ρ * w / 4)
    (hmass : GrowingMenuMassBound w₀ T A)
    (hexceptional : ExponentialScalarBound (growingQuotientExceptionalTotal w₀ X)) :
    OrderForwardEstimate s (weightedSecondaryError s w₀ T X A θ) :=
  OrderForwardEstimate.add
    (weightedColdOnly_orderForwardEstimate s
      (fun n => ∑ b ∈ Finset.range n,
        weightedGrowingColdRow s w₀ T A θ n b * orderMomentRatio s b) w₀ T A θ
      hρ hρ8 hw₀ hT hA hgap hmass (Filter.Eventually.of_forall (fun _ => le_rfl)))
    (ExponentialScalarBound.toOrderForwardEstimate s hexceptional)

end Menu

end SymmetricSubgroupAsymptotics.OrderMoments

end
