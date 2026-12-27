import SymmetricSubgroupAsymptotics.Binary.BinaryKernelRankTailNumerics
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairSummedSource

/-!
# Weighted binary rank tails

The hot sources of a binary rank tail are charged with the weight `(b!)^s`. It raises the
factorial power of the raw tail by `s` (`factorial_pow_mul_rankTailRaw`), which the quadratic
deficit of the tail absorbs. Hence the weighted exceptional scalar of a weighted pair source
with a binary rank tail decays (`binaryRankTail_orderExceptional`).

`BinaryKernelRankTailNumerics.exponentialBound` asks for width at least `12`. At a smaller even
width the pointing leaves a linear loss, which the quadratic deficit also absorbs, at the rate
`b^2/100000` (`pointed_eventually_anyWidth`, `exponentialBound_anyWidth`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter

namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.OrderMoments
open _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu

theorem factorial_pow_mul_rankTailRaw (C : ℝ) (k s b : ℕ) :
    (b.factorial : ℝ) ^ s * BinaryKernelRankTailNumerics.raw C k b =
      BinaryKernelRankTailNumerics.raw C (k + s) b := by
  unfold BinaryKernelRankTailNumerics.raw
  rw [pow_add]
  ring

/-- The rank-tail decay at any even width `2 * h`. -/
theorem pointed_eventually_anyWidth
    (hc : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (h k : ℕ) (a C : ℝ) (ha : 1 ≤ a) (hC : 0 ≤ C) :
    ∀ᶠ b : ℕ in atTop,
      BinaryKernelRankTailNumerics.pointed h a C k b ≤
        (eulerProduct⁻¹ * C) * (2 : ℝ) ^ (-((b : ℝ) ^ 2) / 100000) := by
  filter_upwards [BinaryKernelRankTailNumerics.raw_eventually hc C hC k,
    eventually_ge_atTop (100000 * (2 * h + 2))] with b hb hbw
  have hp0 := fusionHot_pointing_denominator_le b h (by omega)
  have hp : growingQuotientNormalizedPointing b (2 * h) a ≤
      eulerProduct⁻¹ * (2 : ℝ) ^ (-(((b + 2 * h : ℕ) : ℝ) ^ 2) / 16 +
        5 * ((b + 2 * h : ℕ) : ℝ) / 8 + 1 / 4) := by
    unfold growingQuotientNormalizedPointing
    exact (div_le_div_of_nonneg_right
      (div_le_self (by positivity) ha) (exactBenchmark_pos _).le).trans hp0
  have hraw : 0 ≤ BinaryKernelRankTailNumerics.raw C k b := by
    unfold BinaryKernelRankTailNumerics.raw; positivity
  have he : -(((b + 2 * h : ℕ) : ℝ) ^ 2) / 16 +
      5 * ((b + 2 * h : ℕ) : ℝ) / 8 + 1 / 4 +
      ((b : ℝ) ^ 2 / 16 - (b : ℝ) ^ 2 / 50000 + 1 / 4) ≤ -((b : ℝ) ^ 2) / 100000 := by
    have hbw' : (100000 * (2 * (h : ℝ) + 2)) ≤ b := by exact_mod_cast hbw
    have hh0 : (0 : ℝ) ≤ h := by positivity
    have hb1 : (1 : ℝ) ≤ b := by nlinarith
    push_cast
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ b) (sub_nonneg.mpr hbw'),
      mul_nonneg hh0 (sub_nonneg.mpr hb1), mul_nonneg hh0 hh0]
  have heuler : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr euler_positive.le
  have hcombine (x y : ℝ) : (eulerProduct⁻¹ * (2 : ℝ) ^ x) * (C * (2 : ℝ) ^ y) =
      (eulerProduct⁻¹ * C) * (2 : ℝ) ^ (x + y) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    ring
  unfold BinaryKernelRankTailNumerics.pointed
  calc
    _ ≤ (eulerProduct⁻¹ * (2 : ℝ) ^ (-(((b + 2 * h : ℕ) : ℝ) ^ 2) / 16 +
          5 * ((b + 2 * h : ℕ) : ℝ) / 8 + 1 / 4)) *
        (C * (2 : ℝ) ^ ((b : ℝ) ^ 2 / 16 - (b : ℝ) ^ 2 / 50000 + 1 / 4)) :=
      mul_le_mul hp hb hraw (by positivity)
    _ = (eulerProduct⁻¹ * C) * (2 : ℝ) ^ (
        -(((b + 2 * h : ℕ) : ℝ) ^ 2) / 16 + 5 * ((b + 2 * h : ℕ) : ℝ) / 8 + 1 / 4 +
          ((b : ℝ) ^ 2 / 16 - (b : ℝ) ^ 2 / 50000 + 1 / 4)) := hcombine _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) he) (by positivity)

/-- Fixed finite-index rank tails at any even width are admissible exceptional scalars. -/
def exponentialBound_anyWidth
    (hc : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (h k : ℕ) (a C : ℝ) (ha : 1 ≤ a) (hC : 0 ≤ C) :
    ExponentialScalarBound (BinaryKernelRankTailNumerics.pointed h a C k) := by
  let H := eventually_atTop.mp (pointed_eventually_anyWidth hc h k a C ha hC)
  let N := Classical.choose H
  have hN := Classical.choose_spec H
  have heuler : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr euler_positive.le
  refine
    { threshold := max N 1
      rate := 1 / 100000
      constant := eulerProduct⁻¹ * C + 1
      rate_pos := by norm_num
      constant_pos := by positivity
      bound := ?_ }
  intro b hb
  have hn : N ≤ b := (le_max_left _ _).trans hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (le_max_right _ _).trans hb
  have he : -((b : ℝ) ^ 2) / 100000 ≤ -(1 / 100000 : ℝ) * b := by nlinarith
  exact (hN b hn).trans (mul_le_mul (by linarith)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)
    (by positivity) (by positivity))

/-- The weighted exceptional scalar `|U|^s` times the weighted pointing of a rank tail charged
with `(b!)^s`, at any even width. -/
def rankTail_orderExceptional_anyWidth {w : ℕ} (U : Subgroup (Equiv.Perm (Fin w)))
    (h k : ℕ) (C : ℝ) (hw : 2 * h = w) (hC : 0 ≤ C) (s : ℕ)
    (hc : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    ExponentialScalarBound (fun b => (Nat.card U : ℝ) ^ s *
      weightedQuotientNormalizedPointing s b w
        (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) *
      ((b.factorial : ℝ) ^ s * BinaryKernelRankTailNumerics.raw C k b)) := by
  have ha : (1 : ℝ) ≤ Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.card_pos (α := Subgroup.normalizer
      (U : Set (Equiv.Perm (Fin w)))))
  refine ExponentialScalarBound.ofLe
    (exponentialBound_anyWidth hc h (k + s) _ C ha hC)
    ((Nat.card U : ℝ) ^ s) (pow_pos (by exact_mod_cast Nat.card_pos) s) ?_
  intro b _
  have hraw : 0 ≤ BinaryKernelRankTailNumerics.raw C k b := by
    unfold BinaryKernelRankTailNumerics.raw; positivity
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [factorial_pow_mul_rankTailRaw]
  unfold BinaryKernelRankTailNumerics.pointed
  rw [hw]
  exact mul_le_mul_of_nonneg_right
    (weightedQuotientNormalizedPointing_le s b w (lt_of_lt_of_le one_pos ha))
    (by unfold BinaryKernelRankTailNumerics.raw; positivity)

/-- The weighted exceptional scalar of a weighted pair source whose raw exceptional term is a
binary rank tail decays. -/
def binaryRankTail_orderExceptional {w : ℕ} {U : PreE7NonPairActionClass w}
    (S : LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7DegreeTwoPairSummedSource w U)
    (h k : ℕ) (C : ℝ) (hw : 2 * h = w) (hh : 6 ≤ h) (hC : 0 ≤ C)
    (hraw : S.exceptionalRaw = BinaryKernelRankTailNumerics.raw C k) (s : ℕ)
    (hc : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    ExponentialScalarBound (S.orderExceptionalScalar s) := by
  have ha : (1 : ℝ) ≤ preE7ActionNormalizer w U := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.card_pos (α := Subgroup.normalizer
      (preE7NonPairAction w U : Set (Equiv.Perm (Fin w)))))
  refine ExponentialScalarBound.ofLe
    (BinaryKernelRankTailNumerics.exponentialBound hc h (k + s) hh _ C ha hC)
    ((Nat.card (preE7NonPairAction w U) : ℝ) ^ s) (pow_pos (by exact_mod_cast Nat.card_pos) s) ?_
  intro b _
  refine (S.orderExceptionalScalar_le s b).trans_eq ?_
  rw [hraw, factorial_pow_mul_rankTailRaw]
  unfold BinaryKernelRankTailNumerics.pointed
  rw [hw]

/-- The raw rank tail charged with every factorial power, at any even width. -/
def rankTail_rawExceptional_anyWidth {w : ℕ} (U : Subgroup (Equiv.Perm (Fin w)))
    (h k : ℕ) (C : ℝ) (hw : 2 * h = w) (hC : 0 ≤ C)
    (hc : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) (t : ℕ) :
    ExponentialScalarBound (fun b => growingQuotientNormalizedPointing b w
        (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) *
      ((b.factorial : ℝ) ^ t * BinaryKernelRankTailNumerics.raw C k b)) := by
  have ha : (1 : ℝ) ≤ Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.card_pos (α := Subgroup.normalizer
      (U : Set (Equiv.Perm (Fin w)))))
  refine ExponentialScalarBound.ofLe (exponentialBound_anyWidth hc h (k + t) _ C ha hC)
    1 one_pos ?_
  intro b _
  rw [one_mul, factorial_pow_mul_rankTailRaw]
  exact le_of_eq (by unfold BinaryKernelRankTailNumerics.pointed; rw [hw])

/-- The raw exceptional term of a weighted pair source whose raw term is a binary rank tail,
charged with every factorial power, decays. -/
def binaryRankTail_rawExceptional {w : ℕ} {U : PreE7NonPairActionClass w}
    (S : LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7DegreeTwoPairSummedSource w U)
    (h k : ℕ) (C : ℝ) (hw : 2 * h = w) (hh : 6 ≤ h) (hC : 0 ≤ C)
    (hraw : S.exceptionalRaw = BinaryKernelRankTailNumerics.raw C k)
    (hc : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) (t : ℕ) :
    ExponentialScalarBound (fun b => growingQuotientNormalizedPointing b w
      (preE7ActionNormalizer w U) * ((b.factorial : ℝ) ^ t * S.exceptionalRaw b)) := by
  have ha : (1 : ℝ) ≤ preE7ActionNormalizer w U := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.card_pos (α := Subgroup.normalizer
      (preE7NonPairAction w U : Set (Equiv.Perm (Fin w)))))
  refine ExponentialScalarBound.ofLe
    (BinaryKernelRankTailNumerics.exponentialBound hc h (k + t) hh _ C ha hC) 1 one_pos ?_
  intro b _
  rw [one_mul, hraw, factorial_pow_mul_rankTailRaw]
  exact le_of_eq (by unfold BinaryKernelRankTailNumerics.pointed; rw [hw])

/-- A source-weighted moment bound with one main term, in the shape of a source-summed envelope
without a cold term. -/
theorem weightedSummed_of_main {b : ℕ} (W : SourceWeight b)
    (f g : Subgroup (Equiv.Perm (Fin b)) → ℝ) (K E : ℝ)
    (h : (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J * f J) ≤
      W.bound * E + K * ∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J * g J) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J * f J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
        (K * g J + 0 * (2 : ℝ) ^ ((0 : ℝ) * b))) + W.bound * E := by
  refine h.trans_eq ?_
  rw [Finset.mul_sum, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun J _ => by ring

/-- A weighted moment bound with one main term, in the shape of a weighted summed envelope
without a cold term. -/
theorem orderSummed_of_main {s b : ℕ} (f g : Subgroup (Equiv.Perm (Fin b)) → ℝ) (K E : ℝ)
    (h : (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * f J) ≤
      (b.factorial : ℝ) ^ s * E + K * ∑ J : Subgroup (Equiv.Perm (Fin b)),
        (Nat.card J : ℝ) ^ s * g J) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * f J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s *
        (K * g J + 0 * (2 : ℝ) ^ ((0 : ℝ) * b))) + (b.factorial : ℝ) ^ s * E := by
  refine h.trans_eq ?_
  rw [Finset.mul_sum, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun J _ => by ring

end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources

end
