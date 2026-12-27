import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoCentralProductNumerics
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoCentralProductWidthEightNumerics
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoCentralProductLiteralEnvelope
import SymmetricSubgroupAsymptotics.OrderMoments.EarlierOrderPackage

/-!
# Weighted packages of the central-product sources

The central three-pair and four-pair sources (widths `6` and `8`) bound their complete sources
by a source-summed envelope. Their hot sources, those with a large binary or index-three rank,
are counted together with the factorial power `(b!)^17`. In the weighted sum every hot source
is charged with `(b!)^s` more, so the exceptional term becomes `(b!)^(17+s)` times the same
rank tail.

The rank tail has a quadratic deficit in its exponent, which absorbs any fixed factorial power
and the pointing at any fixed even width (`centralTail_eventually`,
`centralTail_exponentialBound`). The source-summed envelopes (`weightedSummed`) and this decay
give the weighted packages (`orderPackage`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu

open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu

/-- The central-product rank tail with factorial power `k`. -/
def centralTail (k b : ℕ) : ℝ :=
  ((Nat.factorial b : ℕ) : ℝ) ^ k *
    ((2 : ℝ) ^ (-((rankTail51Tilt b : ℝ) * (51 / 200) * b)) *
      (subgroupCount (b + 2 * rankTail51Tilt b) : ℝ))

theorem centralTail_nonneg (k b : ℕ) : 0 ≤ centralTail k b := by
  have hs : (0 : ℝ) ≤ subgroupCount (b + 2 * rankTail51Tilt b) := by
    exact_mod_cast (subgroupCount_pos _).le
  unfold centralTail
  positivity

private theorem rankTail_degree_le_three_mul (b : ℕ) (hb : 1 ≤ b) :
    b + 2 * rankTail51Tilt b ≤ 3 * b := by
  unfold rankTail51Tilt
  omega

/-- After pointing at width `2 * h`, the central-product rank tail with any fixed factorial
power keeps a quadratic deficit. -/
theorem centralTail_eventually
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (h k : ℕ) (a F : ℝ) (ha : 1 ≤ a) (hF : 0 ≤ F) :
    ∀ᶠ b : ℕ in atTop,
      growingQuotientNormalizedPointing b (2 * h) a * (F * centralTail k b) ≤
        (eulerProduct⁻¹ * F) * (2 : ℝ) ^ (-((b : ℝ) ^ 2) / 100000) := by
  let epsilon : ℝ := 1 / 10000000
  let gamma : ℝ := 1 / (10000000 * ((k : ℝ) + 1))
  have hepsilon : 0 < epsilon := by norm_num [epsilon]
  have hgamma : 0 < gamma := by positivity
  have hkgamma : (k : ℝ) * gamma ≤ 1 / 10000000 := by
    have hk : (0 : ℝ) ≤ k := by positivity
    have hkg : (k : ℝ) * gamma = k / (10000000 * ((k : ℝ) + 1)) := by
      dsimp only [gamma]
      ring
    rw [hkg, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcoarse epsilon hepsilon)
  filter_upwards [eventually_ge_atTop (max N (100000 * (h + 1))),
    eventually_succ_le_two_rpow hgamma] with b hb hsucc
  let q : ℕ := rankTail51Tilt b
  let M : ℕ := b + 2 * q
  have hbN : N ≤ b := (le_max_left _ _).trans hb
  have hbLarge : 100000 * (h + 1) ≤ b := (le_max_right _ _).trans hb
  have hbLargeR : 100000 * ((h : ℝ) + 1) ≤ b := by exact_mod_cast hbLarge
  have hb1 : 1 ≤ b := by omega
  have hbM : b ≤ M := Nat.le_add_right _ _
  have hMN : N ≤ M := hbN.trans hbM
  have hM3 : M ≤ 3 * b := by
    simpa only [M, q] using! rankTail_degree_le_three_mul b hb1
  have hM3R : (M : ℝ) ≤ 3 * (b : ℝ) := by exact_mod_cast hM3
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have hh0 : (0 : ℝ) ≤ h := by positivity
  have hM2 : (M : ℝ) ^ 2 ≤ 9 * (b : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (3 * (b : ℝ) - M)]
  have hs := hN M hMN
  have hpoint0 := fusionHot_pointing_denominator_le b h (by omega)
  have hpoint : growingQuotientNormalizedPointing b (2 * h) a ≤
      eulerProduct⁻¹ *
        (2 : ℝ) ^ (-((b + 2 * h : ℕ) : ℝ) ^ 2 / 16 +
          5 * ((b + 2 * h : ℕ) : ℝ) / 8 + 1 / 4) := by
    unfold growingQuotientNormalizedPointing
    calc
      _ ≤ (((b + 2 * h).factorial : ℝ) / (b.factorial : ℝ)) /
          exactBenchmark (b + 2 * h) := by
        have hnum : 0 ≤ (((b + 2 * h).factorial : ℝ) /
            (b.factorial : ℝ)) := by positivity
        apply div_le_div_of_nonneg_right _ (exactBenchmark_pos (b + 2 * h)).le
        exact div_le_self hnum ha
      _ ≤ _ := hpoint0
  have hfacNat := factorial_le_succ_pow b
  have hfac : ((b.factorial : ℕ) : ℝ) ^ k ≤
      (2 : ℝ) ^ ((k : ℝ) * gamma * (b : ℝ) ^ 2) := by
    have hfacR : ((b.factorial : ℕ) : ℝ) ≤
        (((b + 1 : ℕ) : ℝ) ^ b) := by exact_mod_cast hfacNat
    have hpow := pow_le_pow_left₀ (by positivity) hfacR k
    have hsuccpow := pow_le_pow_left₀ (by positivity) hsucc (k * b)
    calc
      ((b.factorial : ℕ) : ℝ) ^ k ≤
          ((((b + 1 : ℕ) : ℝ) ^ b) ^ k) := hpow
      _ = (((b + 1 : ℕ) : ℝ) ^ (k * b)) := by ring
      _ ≤ (((2 : ℝ) ^ (gamma * b)) ^ (k * b)) := hsuccpow
      _ = (2 : ℝ) ^ ((k : ℝ) * gamma * (b : ℝ) ^ 2) := by
        rw [← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        push_cast
        ring
  have hsquare := y1RankTail_squareCompletion b
  have hexponent :
      (-((b + 2 * h : ℕ) : ℝ) ^ 2 / 16 +
          5 * ((b + 2 * h : ℕ) : ℝ) / 8 + 1 / 4) +
        (k : ℝ) * gamma * (b : ℝ) ^ 2 +
        (-((q : ℝ) * (51 / 200) * b)) +
        (1 / 16 + epsilon) * (M : ℝ) ^ 2 ≤
          -((b : ℝ) ^ 2) / 100000 := by
    have heM : epsilon * (M : ℝ) ^ 2 ≤
        9 * epsilon * (b : ℝ) ^ 2 := by
      calc
        _ ≤ epsilon * (9 * (b : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hM2 hepsilon.le
        _ = _ := by ring
    have hsquare' :
        (M : ℝ) ^ 2 / 16 - (q : ℝ) * (51 / 200) * b ≤
          (b : ℝ) ^ 2 / 16 - (b : ℝ) ^ 2 / 40000 + 1 / 4 := by
      simpa only [M, q, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using!
        hsquare
    have hkg : (k : ℝ) * gamma * (b : ℝ) ^ 2 ≤ 1 / 10000000 * (b : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hkgamma (by positivity)
    have hlin : 5 * (b : ℝ) / 8 + 5 * (h : ℝ) / 4 + 1 / 2 ≤
        14 / 1000000 * (b : ℝ) ^ 2 := by
      have hb2 : 100000 * ((h : ℝ) + 1) * b ≤ (b : ℝ) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hbLargeR hb0]
      nlinarith [mul_nonneg hh0 hb0]
    dsimp only [epsilon] at heM ⊢
    push_cast at hsquare' ⊢
    nlinarith [mul_nonneg hh0 hb0, mul_nonneg hh0 hh0]
  have hconst : 0 ≤ eulerProduct⁻¹ * F :=
    mul_nonneg (inv_nonneg.mpr euler_positive.le) hF
  dsimp only [q, M] at hs
  have hsource :
      F * centralTail k b ≤
        F * ((Nat.factorial b : ℕ) : ℝ) ^ k *
          ((2 : ℝ) ^ (-((q : ℝ) * (51 / 200) * b)) *
            (2 : ℝ) ^ ((1 / 16 + epsilon) * (M : ℝ) ^ 2)) := by
    have hassoc : F * centralTail k b = F * ((Nat.factorial b : ℕ) : ℝ) ^ k *
        ((2 : ℝ) ^ (-((rankTail51Tilt b : ℝ) * (51 / 200) * b)) *
          (subgroupCount (b + 2 * rankTail51Tilt b) : ℝ)) := by
      unfold centralTail
      ring
    rw [hassoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs (by positivity))
      (mul_nonneg hF (by positivity))
  have hpointUpper : 0 ≤ eulerProduct⁻¹ *
      (2 : ℝ) ^ (-((b + 2 * h : ℕ) : ℝ) ^ 2 / 16 +
        5 * ((b + 2 * h : ℕ) : ℝ) / 8 + 1 / 4) :=
    mul_nonneg (inv_nonneg.mpr euler_positive.le) (by positivity)
  have hsourceLower : 0 ≤ F * centralTail k b := mul_nonneg hF (centralTail_nonneg k b)
  have hrpow4 (a c d f : ℝ) :
      (2 : ℝ) ^ a * (2 : ℝ) ^ f *
          ((2 : ℝ) ^ c * (2 : ℝ) ^ d) =
        (2 : ℝ) ^ (a + f + c + d) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  calc
    _ ≤ (eulerProduct⁻¹ *
          (2 : ℝ) ^ (-((b + 2 * h : ℕ) : ℝ) ^ 2 / 16 +
            5 * ((b + 2 * h : ℕ) : ℝ) / 8 + 1 / 4)) *
        (F * ((Nat.factorial b : ℕ) : ℝ) ^ k *
          ((2 : ℝ) ^ (-((q : ℝ) * (51 / 200) * b)) *
            (2 : ℝ) ^ ((1 / 16 + epsilon) * (M : ℝ) ^ 2))) :=
      mul_le_mul hpoint hsource hsourceLower hpointUpper
    _ ≤ (eulerProduct⁻¹ *
          (2 : ℝ) ^ (-((b + 2 * h : ℕ) : ℝ) ^ 2 / 16 +
            5 * ((b + 2 * h : ℕ) : ℝ) / 8 + 1 / 4)) *
        (F * (2 : ℝ) ^ ((k : ℝ) * gamma * (b : ℝ) ^ 2) *
          ((2 : ℝ) ^ (-((q : ℝ) * (51 / 200) * b)) *
            (2 : ℝ) ^ ((1 / 16 + epsilon) * (M : ℝ) ^ 2))) := by
      apply mul_le_mul_of_nonneg_left _ hpointUpper
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfac hF) (by positivity)
    _ = (eulerProduct⁻¹ * F) *
        (2 : ℝ) ^
          ((-((b + 2 * h : ℕ) : ℝ) ^ 2 / 16 +
              5 * ((b + 2 * h : ℕ) : ℝ) / 8 + 1 / 4) +
            (k : ℝ) * gamma * (b : ℝ) ^ 2 +
            (-((q : ℝ) * (51 / 200) * b)) +
            (1 / 16 + epsilon) * (M : ℝ) ^ 2) := by
      rw [← hrpow4]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent) hconst

/-- The pointed central-product rank tail is an admissible exceptional scalar. -/
def centralTail_exponentialBound
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (h k : ℕ) (a F : ℝ) (ha : 1 ≤ a) (hF : 0 ≤ F) :
    ExponentialScalarBound (fun b =>
      growingQuotientNormalizedPointing b (2 * h) a * (F * centralTail k b)) := by
  let H := eventually_atTop.mp (centralTail_eventually hcoarse h k a F ha hF)
  let N := Classical.choose H
  have hN := Classical.choose_spec H
  have hK : 0 ≤ eulerProduct⁻¹ * F := mul_nonneg (inv_nonneg.mpr euler_positive.le) hF
  refine
    { threshold := max N 1
      rate := 1 / 100000
      constant := eulerProduct⁻¹ * F + 1
      rate_pos := by norm_num
      constant_pos := by linarith
      bound := ?_ }
  intro b hb
  have hn : N ≤ b := (le_max_left _ _).trans hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (le_max_right _ _).trans hb
  have he : -((b : ℝ) ^ 2) / 100000 ≤ -(1 / 100000 : ℝ) * b := by nlinarith
  exact (hN b hn).trans (mul_le_mul (by linarith)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)
    (by positivity) (by positivity))

/-- The weighted exceptional scalar `|U|^s` times the weighted pointing of `F (b!)^17` times
the rank tail, charged with `(b!)^s`, at even width. -/
def centralTail_orderExceptional {w : ℕ} (U : Subgroup (Equiv.Perm (Fin w)))
    (h : ℕ) (hw : 2 * h = w) (F : ℝ) (hF : 0 ≤ F) (s : ℕ)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    ExponentialScalarBound (fun b => (Nat.card U : ℝ) ^ s *
      weightedQuotientNormalizedPointing s b w
        (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) *
      ((b.factorial : ℝ) ^ s * (F * centralTail 17 b))) := by
  have ha : (1 : ℝ) ≤ Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.card_pos (α := Subgroup.normalizer
      (U : Set (Equiv.Perm (Fin w)))))
  refine ExponentialScalarBound.ofLe
    (centralTail_exponentialBound hcoarse h (17 + s) _ F ha hF)
    ((Nat.card U : ℝ) ^ s) (pow_pos (by exact_mod_cast Nat.card_pos) s) ?_
  intro b _
  have hfac : (b.factorial : ℝ) ^ s * (F * centralTail 17 b) = F * centralTail (17 + s) b := by
    unfold centralTail
    push_cast
    ring
  rw [mul_assoc, hfac]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [hw]
  exact mul_le_mul_of_nonneg_right
    (weightedQuotientNormalizedPointing_le s b w (lt_of_lt_of_le one_pos ha))
    (mul_nonneg hF (centralTail_nonneg _ b))

/-- The raw central tail `F (b!)^17` charged with any factorial power decays after pointing, at
even width. -/
def centralTail_rawExceptional {w : ℕ} (U : Subgroup (Equiv.Perm (Fin w)))
    (h : ℕ) (hw : 2 * h = w) (F : ℝ) (hF : 0 ≤ F)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) (t : ℕ) :
    ExponentialScalarBound (fun b => growingQuotientNormalizedPointing b w
        (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) *
      ((b.factorial : ℝ) ^ t * (F * centralTail 17 b))) := by
  have ha : (1 : ℝ) ≤ Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.card_pos (α := Subgroup.normalizer
      (U : Set (Equiv.Perm (Fin w)))))
  refine ExponentialScalarBound.ofLe
    (centralTail_exponentialBound hcoarse h (17 + t) _ F ha hF) 1 one_pos ?_
  intro b _
  have hfac : (b.factorial : ℝ) ^ t * (F * centralTail 17 b) = F * centralTail (17 + t) b := by
    unfold centralTail
    push_cast
    ring
  rw [one_mul, hfac]
  exact le_of_eq (by rw [hw])

/-- Every complete source sum is at most the complete quotient weight. -/
theorem fusionCompleteSourceSum_le_completeQuotientWeight {w b : ℕ}
    (U : Subgroup (Equiv.Perm (Fin w)))
    (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop) (J : Subgroup (Equiv.Perm (Fin b))) :
    fusionCompleteSourceSum U P J ≤ completeQuotientWeight (R := U) J := by
  unfold fusionCompleteSourceSum completeQuotientWeight completeQuotientCount
  rw [Nat.cast_sum]
  convert Finset.sum_le_sum (s := Finset.univ) (fun N _ =>
    fusionSurvivingEpiCount_le_groupEpimorphism_card U P N J) using 1 <;>
    congr 1 <;> ext N <;> simp

/-! ### Width eight -/

namespace PreE7DegreeEightCentralProductSource

open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7DegreeEightCentralProductSource

variable {U : PreE7NonPairActionClass 8} (C : Data U)

theorem literalExceptionalEnvelope_eq (b : ℕ) :
    C.literalExceptionalEnvelope b =
      (2 * PreE7CentralProductRankTailData.normalCount C) * centralTail 17 b := by
  unfold PreE7CentralProductRankTailData.literalExceptionalEnvelope centralTail
  ring

/-- The source-summed envelope of the width-eight source, for every source weight. -/
theorem weightedSummed (b : ℕ)
    (P : Subgroup (preE7NonPairAction 8 U × Equiv.Perm (Fin b)) → Prop) (W : SourceWeight b) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * fusionCompleteSourceSum (preE7NonPairAction 8 U) P J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
        ((mainConstant C * (2 : ℝ) ^ ((0 : ℝ) * b)) *
            completeQuotientWeight (R := preE7NonPairAction 8 U ⧸ C.E) J +
          coldConstant C * (2 : ℝ) ^ ((3 / 5 : ℝ) * b))) +
        W.bound * C.literalExceptionalEnvelope b := by
  refine (Finset.sum_le_sum (fun J _ => mul_le_mul_of_nonneg_left
    (fusionCompleteSourceSum_le_completeQuotientWeight _ P J)
    (W.weight_nonneg J))).trans ?_
  exact (PreE7CentralProductRankTailData.quotientSummedEnvelope C).weightedSummed b W

theorem literalExceptionalEnvelope_nonneg (b : ℕ) : 0 ≤ C.literalExceptionalEnvelope b := by
  rw [literalExceptionalEnvelope_eq]
  exact mul_nonneg (mul_nonneg (by norm_num) (PreE7CentralProductRankTailData.normalCount_nonneg C))
    (centralTail_nonneg _ b)

/-- The weighted package of the width-eight central-product source. -/
def orderPackage : PreE7EarlierOrderPackage .saprim 8 U :=
  PreE7EarlierOrderPackage.ofSummedBase (numericalPackage C) rfl C.action C.action_injective
    C.literalExceptionalEnvelope (literalExceptionalEnvelope_nonneg C)
    (fun b P _ W => weightedSummed C b P W)
    (fun hc t => by
      have h := centralTail_rawExceptional (preE7NonPairAction 8 U) 4 rfl
        (2 * PreE7CentralProductRankTailData.normalCount C)
        (mul_nonneg (by norm_num) (PreE7CentralProductRankTailData.normalCount_nonneg C)) hc t
      simpa only [literalExceptionalEnvelope_eq] using h)
    (by norm_num)

end PreE7DegreeEightCentralProductSource

/-! ### Width six -/

namespace PreE7DegreeSixCentralProductSource

open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7DegreeSixCentralProductSource

variable {U : PreE7NonPairActionClass 6} (C : PreE7DegreeSixCentralProductSource U)

theorem exceptionalEnvelope_eq (b : ℕ) :
    C.exceptionalEnvelope b = (2 * C.fullConstant) * centralTail 17 b := by
  unfold PreE7DegreeSixCentralProductSource.exceptionalEnvelope centralTail
  ring

/-- The source-summed envelope of the width-six source, for every source weight. -/
theorem weightedSummed (b : ℕ)
    (P : Subgroup (preE7NonPairAction 6 U × Equiv.Perm (Fin b)) → Prop) (W : SourceWeight b) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * fusionCompleteSourceSum (preE7NonPairAction 6 U) P J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
        ((C.mainConstant * (2 : ℝ) ^ ((0 : ℝ) * b)) *
            completeQuotientWeight (R := C.R) J +
          C.coldConstant * (2 : ℝ) ^ ((3 / 5 : ℝ) * b))) +
        W.bound * C.exceptionalEnvelope b := by
  have h := _root_.SymmetricSubgroupAsymptotics.OrderMoments.SourceWeight.sum_mul_le_of_hot_cold W
    (fun J => fusionCompleteSourceSum (preE7NonPairAction 6 U) P J)
    (fun J => C.mainConstant * completeQuotientWeight (R := C.R) J +
      C.coldConstant * (2 : ℝ) ^ ((3 / 5 : ℝ) * b))
    (CentralProductRankHot b) (C.exceptionalEnvelope b)
    (fun J => fusionCompleteSourceSum_nonneg _ _ J)
    (fun J => add_nonneg
      (mul_nonneg C.mainConstant_nonneg (completeQuotientWeight_nonneg J))
      (mul_nonneg C.coldConstant_nonneg (by positivity)))
    (fun J hJ => (fusionCompleteSourceSum_le_completeQuotientWeight _ P J).trans
      (C.completeWeight_cold b J hJ)) ?_
  · simpa only [zero_mul, Real.rpow_zero, mul_one] using! h
  · refine (Finset.sum_le_sum (fun J _ =>
      (fusionCompleteSourceSum_le_completeQuotientWeight _ P J).trans
        (C.completeWeight_full b J))).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (le_of_eq (mul_comm _ _)).trans ?_
    exact (mul_le_mul_of_nonneg_left (centralProductRankHot_card_le b)
      (mul_nonneg C.fullConstant_nonneg (by positivity))).trans
      (C.exceptional_term_le_envelope b)

/-- The weighted package of the width-six central-product source. -/
def orderPackage : PreE7EarlierOrderPackage .saprim 6 U :=
  PreE7EarlierOrderPackage.ofSummedBase C.numericalPackage rfl C.action C.action_injective
    C.exceptionalEnvelope (fun b => by
      rw [exceptionalEnvelope_eq]
      exact mul_nonneg (mul_nonneg (by norm_num) C.fullConstant_nonneg) (centralTail_nonneg _ b))
    (fun b P _ W => C.weightedSummed b P W)
    (fun hc t => by
      have h := centralTail_rawExceptional (preE7NonPairAction 6 U) 3 rfl
        (2 * C.fullConstant) (mul_nonneg (by norm_num) C.fullConstant_nonneg) hc t
      simpa only [exceptionalEnvelope_eq] using h)
    (by norm_num)

end PreE7DegreeSixCentralProductSource

end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources

end
