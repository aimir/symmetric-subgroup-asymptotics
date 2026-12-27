import SymmetricSubgroupAsymptotics.OrderMoments.TiltedTailDecay
import SymmetricSubgroupAsymptotics.OrderMoments.EarlierOrderPackage
import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7B6Y1Menu
import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7Sns2HotScalar

/-!
# Weighted rows of the `B6`, `Y1`, and `SNS2` owners

These three owners have no main coefficient. Each sums the complete sources `J` of degree `b`
with a cold bound on the sources of low rank and a count of the hot sources. In the weighted sum
the hot sources are charged with `|J|^s ≤ (b!)^s`, so the row of an owner is a cold tail
`T(b) 2^{θ b}` and an exceptional term, the hot count multiplied by `(b!)^s`
(`tailOnly_orderBound`).

For `B6` and `Y1` the hot count is a tilted rank tail, which decays with any factorial power
(`TiltedTailDecay`). The `SNS2` exceptional term is at most `|U|^s (b!)^s` times the exceptional
scalar of the count; its decay over all widths is proved with the `SNS2` menu.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

open Non2UnipotentPrefixFiniteMenu

/-- The weighted local bound of a row with zero main coefficient, from a weighted summed source
bound with cold tail `T 2^{θ b}` and exceptional term `E`. -/
theorem tailOnly_orderBound {w b : ℕ} (U : Subgroup (Equiv.Perm (Fin w)))
    (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop) (hP : FusionOrbitNatural U P) (s : ℕ)
    (T θ E : ℝ)
    (hsum : (∑ J : Subgroup (Equiv.Perm (Fin b)),
        (Nat.card J : ℝ) ^ s * fusionCompleteSourceSum U P J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)),
        (Nat.card J : ℝ) ^ s * (T * (2 : ℝ) ^ (θ * b))) + E) :
    (∑ᶠ K : FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P), (Nat.card K.1 : ℝ) ^ s) /
        weightedBenchmark s (b + w) ≤
      (Nat.card U : ℝ) ^ s *
          (weightedWidthColdKernel s b w T
            (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) θ *
            orderMomentRatio s b) +
        (Nat.card U : ℝ) ^ s * weightedQuotientNormalizedPointing s b w
          (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) * E := by
  have h := fusionPhysical_growingQuotient_additiveTail_summedExceptional_orderKernel_bound
    (R := PUnit.{1}) U P hP s (v := 1) (1 : PUnit.{1} →* Equiv.Perm (Fin 1))
    (fun _ _ _ => Subsingleton.elim _ _) 0 T 0 θ 0 0 E le_rfl
    (by simpa only [zero_mul, zero_add] using hsum)
  have hhot : growingQuotientHotKernel (orderMoment s) b w 1 0
      (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) 0 0 0 = 0 := by
    simpa using growingQuotientHotKernel_mul_left (orderMoment s) b w 1 0 1
      (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) 0 0 0
  have hcold : weightedWidthColdKernel s b w 0
      (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) 0 = 0 := by
    simpa using weightedWidthColdKernel_mul_left s b w 0 1
      (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) 0
  simp only [hhot, hcold, zero_mul, zero_add] at h
  exact h

end SymmetricSubgroupAsymptotics.OrderMoments

namespace SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu

open OrderMoments

/-! ### `B6` -/

namespace PreE7B6RankTailCertificate

variable {w : ℕ} {i : PreE7NonPairActionClass w} (C : PreE7B6RankTailCertificate w i)

/-- The summed source of a `B6` owner, for any source weight. -/
theorem weightedSummed (b : ℕ) (W : SourceWeight b)
    (P : Subgroup (preE7NonPairAction w i × Equiv.Perm (Fin b)) → Prop) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * fusionCompleteSourceSum (preE7NonPairAction w i) P J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
        (C.coldConstant * (1 + b) * (2 : ℝ) ^ ((4 / 3 : ℝ) * b))) +
        W.bound *
          (C.normalCount * tiltedTail b6RankTailExponent (13 / 50) 16 b) := by
  have hc := C.coldConstant_nonneg
  have hn := C.normalCount_nonneg
  refine W.sum_mul_le_of_hot_cold _ _ (BinaryRankHot (13 / 50)) _
    (fun J => fusionCompleteSourceSum_nonneg _ P J) (fun _ => by positivity)
    (fun J hJ => C.cold b P J hJ) ?_
  calc
    _ ≤ ∑ _J ∈ Finset.univ.filter
          (fun J : Subgroup (Equiv.Perm (Fin b)) => BinaryRankHot (13 / 50) J),
        C.normalCount * ((Nat.factorial b : ℕ) : ℝ) ^ 16 :=
      Finset.sum_le_sum (fun J _ => C.full b P J)
    _ = C.normalCount * ((Nat.factorial b : ℕ) : ℝ) ^ 16 *
        ((Finset.univ.filter
          (fun J : Subgroup (Equiv.Perm (Fin b)) => BinaryRankHot (13 / 50) J)).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ C.normalCount * ((Nat.factorial b : ℕ) : ℝ) ^ 16 *
        ((2 : ℝ) ^ (-((b6RankTailExponent b : ℝ) * (13 / 50) * b)) *
          (subgroupCount (b + 2 * b6RankTailExponent b) : ℝ)) :=
      mul_le_mul_of_nonneg_left (binaryRankHot_card_le (13 / 50) b (b6RankTailExponent b))
        (by positivity)
    _ = _ := by
      unfold tiltedTail
      ring

/-- The weighted summed source of a `B6` owner with the order weight. -/
theorem orderSummed (s b : ℕ)
    (P : Subgroup (preE7NonPairAction w i × Equiv.Perm (Fin b)) → Prop) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        (Nat.card J : ℝ) ^ s * fusionCompleteSourceSum (preE7NonPairAction w i) P J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s *
        (C.coldConstant * (1 + b) * (2 : ℝ) ^ ((4 / 3 : ℝ) * b))) +
        (b.factorial : ℝ) ^ s *
          (C.normalCount * tiltedTail b6RankTailExponent (13 / 50) 16 b) :=
  C.weightedSummed b (orderSourceWeight s b) P

/-- The weighted exceptional scalar of a `B6` owner. -/
def orderExceptional (s b : ℕ) : ℝ :=
  (Nat.card (preE7NonPairAction w i) : ℝ) ^ s *
    weightedQuotientNormalizedPointing s b w (preE7ActionNormalizer w i) *
    ((b.factorial : ℝ) ^ s * (C.normalCount * tiltedTail b6RankTailExponent (13 / 50) 16 b))

/-- The weighted local bound of a `B6` owner. -/
theorem orderBound (s b : ℕ)
    (P : Subgroup (preE7NonPairAction w i × Equiv.Perm (Fin b)) → Prop)
    (hP : FusionOrbitNatural (preE7NonPairAction w i) P) :
    (∑ᶠ K : FusionOrbitFamily (preE7NonPairAction w i)
        (FusionAcceptedOrbitPredicate (preE7NonPairAction w i) P), (Nat.card K.1 : ℝ) ^ s) /
        weightedBenchmark s (b + w) ≤
      (Nat.card (preE7NonPairAction w i) : ℝ) ^ s *
          (weightedWidthColdKernel s b w (C.coldConstant * (1 + b))
            (preE7ActionNormalizer w i) (4 / 3) * orderMomentRatio s b) +
        C.orderExceptional s b :=
  tailOnly_orderBound (preE7NonPairAction w i) P hP s (C.coldConstant * (1 + b)) (4 / 3) _
    (C.orderSummed s b P)

/-- The weighted exceptional scalar of a `B6` owner decays. -/
def orderExceptional_decay
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) (s : ℕ) :
    ExponentialScalarBound (C.orderExceptional s) :=
  tiltedTail_orderExceptional (preE7NonPairAction w i) hcoarse b6RankTailExponent (13 / 50)
    (1 / 10000) (by norm_num)
    (fun b hb => by unfold b6RankTailExponent; omega)
    (fun b => by have := C.square_completion b; linarith)
    16 C.normalCount C.normalCount_nonneg s

/-- The hot count of a `B6` owner charged with any factorial power decays once pointed. -/
def rawExceptional (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) (t : ℕ) :
    ExponentialScalarBound (fun b => growingQuotientNormalizedPointing b w
      (preE7ActionNormalizer w i) *
      ((b.factorial : ℝ) ^ t * (C.normalCount * tiltedTail b6RankTailExponent (13 / 50) 16 b))) :=
  tiltedTail_rawExceptional (preE7NonPairAction w i) hcoarse b6RankTailExponent (13 / 50)
    (1 / 10000) (by norm_num)
    (fun b hb => by unfold b6RankTailExponent; omega)
    (fun b => by have := C.square_completion b; linarith)
    16 C.normalCount C.normalCount_nonneg t

end PreE7B6RankTailCertificate

/-! ### `Y1` -/

namespace PreE7Y1RankTailCertificate

variable {w : ℕ} {i : PreE7NonPairActionClass w} (C : PreE7Y1RankTailCertificate w i)

/-- The summed source of a `Y1` owner, for any source weight. -/
theorem weightedSummed (b : ℕ) (W : SourceWeight b)
    (P : Subgroup (preE7NonPairAction w i × Equiv.Perm (Fin b)) → Prop) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * fusionCompleteSourceSum (preE7NonPairAction w i) P J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
        (C.coldConstant * (1 + b) * (2 : ℝ) ^ ((153 / 200 : ℝ) * b))) +
        W.bound *
          (C.normalCount * tiltedTail rankTail51Tilt (51 / 200) 17 b) := by
  have hc := C.coldConstant_nonneg
  have hn := C.normalCount_nonneg
  refine W.sum_mul_le_of_hot_cold _ _ (IndexThreeRankHot (51 / 200)) _
    (fun J => fusionCompleteSourceSum_nonneg _ P J) (fun _ => by positivity)
    (fun J hJ => C.cold b P J hJ) ?_
  calc
    _ ≤ ∑ _J ∈ Finset.univ.filter
          (fun J : Subgroup (Equiv.Perm (Fin b)) => IndexThreeRankHot (51 / 200) J),
        C.normalCount * ((Nat.factorial b : ℕ) : ℝ) ^ 16 :=
      Finset.sum_le_sum (fun J _ => C.full b P J)
    _ = C.normalCount * ((Nat.factorial b : ℕ) : ℝ) ^ 16 *
        ((Finset.univ.filter
          (fun J : Subgroup (Equiv.Perm (Fin b)) => IndexThreeRankHot (51 / 200) J)).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ C.normalCount * ((Nat.factorial b : ℕ) : ℝ) ^ 16 *
        ((Nat.factorial b : ℝ) *
          ((2 : ℝ) ^ (-((rankTail51Tilt b : ℝ) * (51 / 200) * b)) *
            (subgroupCount (b + 2 * rankTail51Tilt b) : ℝ))) :=
      mul_le_mul_of_nonneg_left ((indexThreeRankHot_card_le (51 / 200) b).trans
        (mul_le_mul_of_nonneg_left (binaryRankHot51_card_le b) (Nat.cast_nonneg _)))
        (by positivity)
    _ = _ := by
      unfold tiltedTail
      ring

/-- The weighted summed source of a `Y1` owner with the order weight. -/
theorem orderSummed (s b : ℕ)
    (P : Subgroup (preE7NonPairAction w i × Equiv.Perm (Fin b)) → Prop) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        (Nat.card J : ℝ) ^ s * fusionCompleteSourceSum (preE7NonPairAction w i) P J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s *
        (C.coldConstant * (1 + b) * (2 : ℝ) ^ ((153 / 200 : ℝ) * b))) +
        (b.factorial : ℝ) ^ s *
          (C.normalCount * tiltedTail rankTail51Tilt (51 / 200) 17 b) :=
  C.weightedSummed b (orderSourceWeight s b) P

/-- The weighted exceptional scalar of a `Y1` owner. -/
def orderExceptional (s b : ℕ) : ℝ :=
  (Nat.card (preE7NonPairAction w i) : ℝ) ^ s *
    weightedQuotientNormalizedPointing s b w (preE7ActionNormalizer w i) *
    ((b.factorial : ℝ) ^ s * (C.normalCount * tiltedTail rankTail51Tilt (51 / 200) 17 b))

/-- The weighted local bound of a `Y1` owner. -/
theorem orderBound (s b : ℕ)
    (P : Subgroup (preE7NonPairAction w i × Equiv.Perm (Fin b)) → Prop)
    (hP : FusionOrbitNatural (preE7NonPairAction w i) P) :
    (∑ᶠ K : FusionOrbitFamily (preE7NonPairAction w i)
        (FusionAcceptedOrbitPredicate (preE7NonPairAction w i) P), (Nat.card K.1 : ℝ) ^ s) /
        weightedBenchmark s (b + w) ≤
      (Nat.card (preE7NonPairAction w i) : ℝ) ^ s *
          (weightedWidthColdKernel s b w (C.coldConstant * (1 + b))
            (preE7ActionNormalizer w i) (153 / 200) * orderMomentRatio s b) +
        C.orderExceptional s b :=
  tailOnly_orderBound (preE7NonPairAction w i) P hP s (C.coldConstant * (1 + b)) (153 / 200) _
    (C.orderSummed s b P)

/-- The weighted exceptional scalar of a `Y1` owner decays. -/
def orderExceptional_decay
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) (s : ℕ) :
    ExponentialScalarBound (C.orderExceptional s) :=
  tiltedTail_orderExceptional (preE7NonPairAction w i) hcoarse rankTail51Tilt (51 / 200)
    (1 / 40000) (by norm_num)
    (fun b hb => by unfold rankTail51Tilt; omega)
    (fun b => by have := C.square_completion b; linarith)
    17 C.normalCount C.normalCount_nonneg s

/-- The hot count of a `Y1` owner charged with any factorial power decays once pointed. -/
def rawExceptional (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) (t : ℕ) :
    ExponentialScalarBound (fun b => growingQuotientNormalizedPointing b w
      (preE7ActionNormalizer w i) *
      ((b.factorial : ℝ) ^ t * (C.normalCount * tiltedTail rankTail51Tilt (51 / 200) 17 b))) :=
  tiltedTail_rawExceptional (preE7NonPairAction w i) hcoarse rankTail51Tilt (51 / 200)
    (1 / 40000) (by norm_num)
    (fun b hb => by unfold rankTail51Tilt; omega)
    (fun b => by have := C.square_completion b; linarith)
    17 C.normalCount C.normalCount_nonneg t

end PreE7Y1RankTailCertificate

/-! ### `SNS2` -/

namespace PreE7Sns2RankTailCertificate

variable {w : ℕ} {i : PreE7NonPairActionClass w} (C : PreE7Sns2RankTailCertificate w i)

/-- The hot count of an `SNS2` owner: the exceptional term of the count. -/
def hotTerm (b : ℕ) : ℝ :=
  C.normalCount * C.outerFactor b *
    ((2 : ℝ) ^ (-(((sns2RankTailTilt b C.quotientRank : ℝ) - C.quotientRank) * (51 / 200) * b)) *
      (subgroupCount (b + 2 * sns2RankTailTilt b C.quotientRank) : ℝ))

theorem hotTerm_nonneg (b : ℕ) : 0 ≤ C.hotTerm b := by
  have hn := C.normalCount_nonneg
  have ho := C.outerFactor_nonneg b
  unfold hotTerm
  positivity

/-- The summed source of an `SNS2` owner, for any source weight. -/
theorem weightedSummed (b : ℕ) (W : SourceWeight b)
    (P : Subgroup (preE7NonPairAction w i × Equiv.Perm (Fin b)) → Prop) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * fusionCompleteSourceSum (preE7NonPairAction w i) P J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
        (C.normalCount * C.outerFactor b *
          (2 : ℝ) ^ (((C.quotientRank : ℝ) * (51 / 200)) * b))) +
        W.bound * C.hotTerm b := by
  have hn := C.normalCount_nonneg
  have ho := C.outerFactor_nonneg b
  refine W.sum_mul_le_of_hot_cold _ _ (BinaryRankHot (51 / 200)) _
    (fun J => fusionCompleteSourceSum_nonneg _ P J) (fun _ => by positivity)
    (fun J hJ => (C.cold b P J hJ).trans_eq (by
      rw [show (C.quotientRank : ℝ) * ((51 / 200) * b) =
        ((C.quotientRank : ℝ) * (51 / 200)) * b by ring])) ?_
  have hweight := binaryRankWeightedHotSum_le_div (51 / 200) b
    (sns2RankTailTilt b C.quotientRank) C.quotientRank (sns2_weight_le_tilt b C.quotientRank)
  calc
    _ ≤ ∑ J ∈ Finset.univ.filter
          (fun J : Subgroup (Equiv.Perm (Fin b)) => BinaryRankHot (51 / 200) J),
        C.normalCount * C.outerFactor b *
          (2 : ℝ) ^ ((C.quotientRank : ℝ) * binaryCharacterRank J) :=
      Finset.sum_le_sum (fun J _ => C.weighted b P J)
    _ = C.normalCount * C.outerFactor b *
        ∑ J ∈ Finset.univ.filter
          (fun J : Subgroup (Equiv.Perm (Fin b)) => BinaryRankHot (51 / 200) J),
          (2 : ℝ) ^ ((C.quotientRank : ℝ) * binaryCharacterRank J) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hweight (by positivity)

/-- The weighted summed source of an `SNS2` owner with the order weight. -/
theorem orderSummed (s b : ℕ)
    (P : Subgroup (preE7NonPairAction w i × Equiv.Perm (Fin b)) → Prop) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        (Nat.card J : ℝ) ^ s * fusionCompleteSourceSum (preE7NonPairAction w i) P J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s *
        (C.normalCount * C.outerFactor b *
          (2 : ℝ) ^ (((C.quotientRank : ℝ) * (51 / 200)) * b))) +
        (b.factorial : ℝ) ^ s * C.hotTerm b :=
  C.weightedSummed b (orderSourceWeight s b) P

/-- The weighted exceptional scalar of an `SNS2` owner. -/
def orderExceptional (s b : ℕ) : ℝ :=
  (Nat.card (preE7NonPairAction w i) : ℝ) ^ s *
    weightedQuotientNormalizedPointing s b w (preE7ActionNormalizer w i) *
    ((b.factorial : ℝ) ^ s * C.hotTerm b)

theorem orderExceptional_nonneg (s b : ℕ) : 0 ≤ C.orderExceptional s b := by
  have := weightedQuotientNormalizedPointing_nonneg s b w (preE7ActionNormalizer_pos w i)
  have := C.hotTerm_nonneg b
  unfold orderExceptional
  positivity

/-- The weighted local bound of an `SNS2` owner. -/
theorem orderBound (s b : ℕ)
    (P : Subgroup (preE7NonPairAction w i × Equiv.Perm (Fin b)) → Prop)
    (hP : FusionOrbitNatural (preE7NonPairAction w i) P) :
    (∑ᶠ K : FusionOrbitFamily (preE7NonPairAction w i)
        (FusionAcceptedOrbitPredicate (preE7NonPairAction w i) P), (Nat.card K.1 : ℝ) ^ s) /
        weightedBenchmark s (b + w) ≤
      (Nat.card (preE7NonPairAction w i) : ℝ) ^ s *
          (weightedWidthColdKernel s b w (C.normalCount * C.outerFactor b)
            (preE7ActionNormalizer w i) ((C.quotientRank : ℝ) * (51 / 200)) *
            orderMomentRatio s b) +
        C.orderExceptional s b :=
  tailOnly_orderBound (preE7NonPairAction w i) P hP s (C.normalCount * C.outerFactor b)
    ((C.quotientRank : ℝ) * (51 / 200)) _ (C.orderSummed s b P)

/-- The weighted exceptional scalar is at most `|U|^s (b!)^s` times that of the count. -/
theorem orderExceptional_le (s b : ℕ) :
    C.orderExceptional s b ≤
      (Nat.card (preE7NonPairAction w i) : ℝ) ^ s * (b.factorial : ℝ) ^ s *
        preE7Sns2ExceptionalScalar C b := by
  have hA := preE7ActionNormalizer_pos w i
  have hpoint := weightedQuotientNormalizedPointing_le s b w hA
  have hhot := C.hotTerm_nonneg b
  have hfac : (0 : ℝ) ≤ (b.factorial : ℝ) ^ s := by positivity
  have hU : (0 : ℝ) ≤ (Nat.card (preE7NonPairAction w i) : ℝ) ^ s := by positivity
  calc
    C.orderExceptional s b =
        (Nat.card (preE7NonPairAction w i) : ℝ) ^ s * (b.factorial : ℝ) ^ s *
          (weightedQuotientNormalizedPointing s b w (preE7ActionNormalizer w i) *
            C.hotTerm b) := by
      unfold orderExceptional
      ring
    _ ≤ (Nat.card (preE7NonPairAction w i) : ℝ) ^ s * (b.factorial : ℝ) ^ s *
          (growingQuotientNormalizedPointing b w (preE7ActionNormalizer w i) *
            C.hotTerm b) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpoint hhot)
        (mul_nonneg hU hfac)
    _ = _ := rfl

end PreE7Sns2RankTailCertificate

end SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu

end
