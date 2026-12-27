import SymmetricSubgroupAsymptotics.OrderMoments.LargeResidualOrderRows
import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7Sns2HotScalar

/-!
# The weighted `SNS2` rows over all widths

The tail and exceptional rows of the `SNS2` menu, with the weight `|H|^s`. The tail slope
`51ℓ/200` of an `SNS2` action exceeds the gap of the generic cold row, so the quarter-square cost
`2^{ℓ²/4}` of its quotient is kept in the exponent, as in the count. The weight multiplies the
normalized coefficient by `|U|^s` and the weighted pointing constant, which the menu mass
absorbs (`sns2OrderCold_orderForwardEstimate`).

The exceptional row of an action is at most `|U|^s (b!)^s` times that of the count, and the total
of the count decays like `2^{-c n²}`. Both factors are at most `(n+1)^{ns}`, so the weighted total
decays (`sns2OrderHot_exponentialScalarBound`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

open Non2UnipotentPrefixFiniteMenu OrderFrontierClosure

/-- A scalar at most `((b+1)^b)^p` times a scalar with eventual quadratic decay decays
exponentially. -/
def exponentialScalarBound_of_succPow_quadratic (p : ℕ) {Y X : ℕ → ℝ} {K c : ℝ}
    (hK : 0 ≤ K) (hc : 0 < c)
    (hYX : ∀ᶠ b : ℕ in atTop, Y b ≤ (((b + 1 : ℕ) : ℝ) ^ b) ^ p * X b)
    (hX : ∀ᶠ b : ℕ in atTop, X b ≤ K * (2 : ℝ) ^ (-c * (b : ℝ) ^ 2)) :
    ExponentialScalarBound Y := by
  let γ : ℝ := c / (2 * ((p : ℝ) + 1))
  have hγ : 0 < γ := by positivity
  have hpγ : ((p : ℝ) + 1) * γ = c / 2 := by
    dsimp only [γ]
    field_simp
  have hpγ' : (p : ℝ) * γ ≤ c / 2 := by nlinarith
  let H := eventually_atTop.mp ((hYX.and hX).and (eventually_succ_le_two_rpow hγ))
  let N := Classical.choose H
  have hN := Classical.choose_spec H
  refine
    { threshold := max N 1
      rate := c / 2
      constant := K + 1
      rate_pos := by positivity
      constant_pos := by positivity
      bound := ?_ }
  intro b hb
  have hbN : N ≤ b := (le_max_left _ _).trans hb
  have hb1 : 1 ≤ b := (le_max_right _ _).trans hb
  obtain ⟨⟨hYb, hXb⟩, hsucc⟩ := hN b hbN
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hpow : (((b + 1 : ℕ) : ℝ) ^ b) ^ p ≤ (2 : ℝ) ^ ((p : ℝ) * γ * (b : ℝ) ^ 2) := by
    calc
      (((b + 1 : ℕ) : ℝ) ^ b) ^ p = ((b + 1 : ℕ) : ℝ) ^ (p * b) := by ring
      _ ≤ ((2 : ℝ) ^ (γ * b)) ^ (p * b) := pow_le_pow_left₀ (by positivity) hsucc _
      _ = (2 : ℝ) ^ ((p : ℝ) * γ * (b : ℝ) ^ 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        push_cast
        ring
  have hexp : (p : ℝ) * γ * (b : ℝ) ^ 2 + -c * (b : ℝ) ^ 2 ≤ -(c / 2) * (b : ℝ) := by
    have hb2 : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
    have h1 : (p : ℝ) * γ * (b : ℝ) ^ 2 ≤ c / 2 * (b : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hpγ' (by positivity)
    have h2 : c / 2 * (b : ℝ) ≤ c / 2 * (b : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hb2 (by positivity)
    linarith
  calc
    Y b ≤ (((b + 1 : ℕ) : ℝ) ^ b) ^ p * X b := hYb
    _ ≤ (((b + 1 : ℕ) : ℝ) ^ b) ^ p * (K * (2 : ℝ) ^ (-c * (b : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hXb (by positivity)
    _ ≤ (2 : ℝ) ^ ((p : ℝ) * γ * (b : ℝ) ^ 2) * (K * (2 : ℝ) ^ (-c * (b : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = K * (2 : ℝ) ^ ((p : ℝ) * γ * (b : ℝ) ^ 2 + -c * (b : ℝ) ^ 2) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring
    _ ≤ K * (2 : ℝ) ^ (-(c / 2) * (b : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) hK
    _ ≤ (K + 1) * (2 : ℝ) ^ (-(c / 2) * (b : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-! ### The weighted `SNS2` menu -/

/-- The weighted tail coefficient of an `SNS2` action. -/
def sns2OrderT (s w : ℕ) (m : PreE7Sns2MenuIndex w) (b : ℕ) : ℝ :=
  (Nat.card (preE7NonPairAction w m.1) : ℝ) ^ s * preE7Sns2MenuCoefficient m b

/-- Its normalized form, with the weighted pointing constant. -/
def sns2OrderNormalized (s w : ℕ) (m : PreE7Sns2MenuIndex w) (b : ℕ) : ℝ :=
  weightedPointingConstant s *
    ((Nat.card (preE7NonPairAction w m.1) : ℝ) ^ s * preE7Sns2NormalizedCoefficient m b)

/-- The weighted exceptional scalar of an `SNS2` action. -/
def sns2OrderX (s w : ℕ) (m : PreE7Sns2MenuIndex w) (b : ℕ) : ℝ :=
  (preE7Sns2MenuCertificate m).orderExceptional s b

theorem sns2OrderT_nonneg (s : ℕ) {w : ℕ} (m : PreE7Sns2MenuIndex w) (b : ℕ) :
    0 ≤ sns2OrderT s w m b :=
  mul_nonneg (by positivity) (preE7Sns2MenuCoefficient_nonneg m b)

theorem sns2OrderNormalized_nonneg (s : ℕ) {w : ℕ} (m : PreE7Sns2MenuIndex w) (b : ℕ) :
    0 ≤ sns2OrderNormalized s w m b :=
  mul_nonneg (weightedPointingConstant_nonneg s)
    (mul_nonneg (by positivity) (preE7Sns2NormalizedCoefficient_nonneg m b))

/-- The normalized weighted menu has the growing mass bound. -/
theorem sns2OrderNormalized_mass (s : ℕ) (hmass : PreE7Sns2NormalizedMenuMassBound) :
    GrowingMenuMassBound 5 (sns2OrderNormalized s)
      (fun w m => preE7Sns2MenuNormalizer (w := w) m) :=
  growingMenuMassBound_of_le 5 (by omega)
    (fun w m => preE7Sns2NormalizedCoefficient (w := w) m) _ _
    (weightedPointingConstant s) s (weightedPointingConstant_nonneg s)
    (fun _ m b => preE7Sns2NormalizedCoefficient_nonneg m b)
    (fun _ m => preE7Sns2MenuNormalizer_pos m)
    (fun w m b => by
      have h := card_pow_le_width_pow (preE7NonPairAction w m.1) s
      have hn := preE7Sns2NormalizedCoefficient_nonneg m b
      have hk := weightedPointingConstant_nonneg s
      unfold sns2OrderNormalized
      calc
        _ ≤ weightedPointingConstant s *
            ((w : ℝ) ^ (w * s) * preE7Sns2NormalizedCoefficient m b) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hn) hk
        _ = _ := by ring)
    hmass

/-- One weighted `SNS2` cold entry, with the quarter-square cost of the quotient inside the
exponent. -/
theorem sns2Order_cold_entry_le (s : ℕ) {w : ℕ} (m : PreE7Sns2MenuIndex w) (b : ℕ) :
    weightedWidthColdKernel s b w (sns2OrderT s w m b) (preE7Sns2MenuNormalizer m)
        (preE7Sns2MenuSlope m) ≤
      (eulerProduct⁻¹ ^ 2 * (((b + w + 1 : ℕ) : ℝ) ^ (w + 2)) *
          (2 : ℝ) ^ ((halfDegree w : ℝ) / 4 + 1 / 4) *
          (sns2OrderNormalized s w m b / preE7Sns2MenuNormalizer m)) *
        (2 : ℝ) ^ (-(w : ℝ) * b / 80 - (w : ℝ) ^ 2 / 80 + 2) := by
  have hT := sns2OrderT_nonneg s m b
  have hA := preE7Sns2MenuNormalizer_pos m
  have hkernel := weightedWidthColdKernel_quadratic_le s b w hT hA (α := preE7Sns2MenuSlope m)
  have hgap := sns2_halfDegree_cold_main_gap (preE7Sns2MenuCertificate m).width_lower
    (preE7Sns2MenuCertificate m).quotientRank_le (b := b)
  have hexp : -(halfDegree w : ℝ) * b / 4 - (halfDegree w : ℝ) ^ 2 / 4 +
        preE7Sns2MenuSlope m * b +
        ((preE7Sns2MenuCertificate m).quotientRank : ℝ) ^ 2 / 4 ≤
      -(w : ℝ) * b / 80 - (w : ℝ) ^ 2 / 80 + 2 := by
    unfold preE7Sns2MenuSlope
    have hr0 : (0 : ℝ) ≤ halfDegree w := by positivity
    linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  have hsplit :
      (2 : ℝ) ^ (-(halfDegree w : ℝ) * b / 4 - (halfDegree w : ℝ) ^ 2 / 4 +
          (halfDegree w : ℝ) / 4 + 1 / 4 + preE7Sns2MenuSlope m * b) *
        (2 : ℝ) ^ (((preE7Sns2MenuCertificate m).quotientRank : ℝ) ^ 2 / 4) =
      (2 : ℝ) ^ ((halfDegree w : ℝ) / 4 + 1 / 4) *
        (2 : ℝ) ^ (-(halfDegree w : ℝ) * b / 4 - (halfDegree w : ℝ) ^ 2 / 4 +
          preE7Sns2MenuSlope m * b +
          ((preE7Sns2MenuCertificate m).quotientRank : ℝ) ^ 2 / 4) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hTeq : sns2OrderT s w m b =
      (Nat.card (preE7NonPairAction w m.1) : ℝ) ^ s * preE7Sns2NormalizedCoefficient m b *
        (2 : ℝ) ^ (((preE7Sns2MenuCertificate m).quotientRank : ℝ) ^ 2 / 4) := by
    unfold sns2OrderT
    rw [preE7Sns2MenuCoefficient_eq_normalized]
    ring
  have hP : 0 ≤ eulerProduct⁻¹ ^ 2 * (((b + w + 1 : ℕ) : ℝ) ^ (w + 2)) *
      (2 : ℝ) ^ ((halfDegree w : ℝ) / 4 + 1 / 4) *
      (sns2OrderNormalized s w m b / preE7Sns2MenuNormalizer m) :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr euler_positive.le) 2)
      (by positivity)) (by positivity))
      (div_nonneg (sns2OrderNormalized_nonneg s m b) hA.le)
  calc
    _ ≤ _ := hkernel
    _ = eulerProduct⁻¹ ^ 2 * (((b + w + 1 : ℕ) : ℝ) ^ (w + 2)) *
          (sns2OrderNormalized s w m b / preE7Sns2MenuNormalizer m) *
          ((2 : ℝ) ^ (-(halfDegree w : ℝ) * b / 4 - (halfDegree w : ℝ) ^ 2 / 4 +
              (halfDegree w : ℝ) / 4 + 1 / 4 + preE7Sns2MenuSlope m * b) *
            (2 : ℝ) ^ (((preE7Sns2MenuCertificate m).quotientRank : ℝ) ^ 2 / 4)) := by
      rw [hTeq]
      unfold sns2OrderNormalized
      ring
    _ = (eulerProduct⁻¹ ^ 2 * (((b + w + 1 : ℕ) : ℝ) ^ (w + 2)) *
          (2 : ℝ) ^ ((halfDegree w : ℝ) / 4 + 1 / 4) *
          (sns2OrderNormalized s w m b / preE7Sns2MenuNormalizer m)) *
        (2 : ℝ) ^ (-(halfDegree w : ℝ) * b / 4 - (halfDegree w : ℝ) ^ 2 / 4 +
          preE7Sns2MenuSlope m * b +
          ((preE7Sns2MenuCertificate m).quotientRank : ℝ) ^ 2 / 4) := by
      rw [hsplit]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow hP

/-- Once the normalized menu overhead is absorbed, every `SNS2` width loses at least
`w n / 100`. -/
theorem sns2OrderColdWidthSum_le (s : ℕ) (hmass : PreE7Sns2NormalizedMenuMassBound) :
    ∀ᶠ n : ℕ in atTop, ∀ w, w ∈ Finset.Ico 5 (n + 1) →
      weightedGrowingColdWidthSum s (n - w) w (sns2OrderT s w)
          (fun m => preE7Sns2MenuNormalizer (w := w) m)
          (fun m => preE7Sns2MenuSlope (w := w) m) ≤
        (2 : ℝ) ^ (-(w : ℝ) * n / 100) := by
  have hoverhead := growingMenuMass_cold_overhead (ι := PreE7Sns2MenuIndex) 5
    (sns2OrderNormalized s) (fun w m => preE7Sns2MenuNormalizer (w := w) m)
    (show (0 : ℝ) < 1 / 100 by norm_num) (by omega)
    (fun _ m b => sns2OrderNormalized_nonneg s m b)
    (fun _ m => preE7Sns2MenuNormalizer_pos m) (sns2OrderNormalized_mass s hmass)
  filter_upwards [hoverhead, eventually_ge_atTop 214] with n hover hn
  intro w hw
  have hww := Finset.mem_Ico.mp hw
  have hwn : w ≤ n := by omega
  have hnadd : n - w + w = n := Nat.sub_add_cancel hwn
  have hsum :
      weightedGrowingColdWidthSum s (n - w) w (sns2OrderT s w)
          (fun m => preE7Sns2MenuNormalizer (w := w) m)
          (fun m => preE7Sns2MenuSlope (w := w) m) ≤
        (eulerProduct⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (w + 2)) *
            (2 : ℝ) ^ ((halfDegree w : ℝ) / 4 + 1 / 4) *
            (∑ m : PreE7Sns2MenuIndex w,
              sns2OrderNormalized s w m (n - w) / preE7Sns2MenuNormalizer m)) *
          (2 : ℝ) ^ (-(w : ℝ) * (n - w) / 80 - (w : ℝ) ^ 2 / 80 + 2) := by
    unfold weightedGrowingColdWidthSum
    calc
      _ ≤ ∑ m : PreE7Sns2MenuIndex w,
          (eulerProduct⁻¹ ^ 2 * (((n - w + w + 1 : ℕ) : ℝ) ^ (w + 2)) *
              (2 : ℝ) ^ ((halfDegree w : ℝ) / 4 + 1 / 4) *
              (sns2OrderNormalized s w m (n - w) / preE7Sns2MenuNormalizer m)) *
            (2 : ℝ) ^ (-(w : ℝ) * (n - w) / 80 - (w : ℝ) ^ 2 / 80 + 2) :=
        Finset.sum_le_sum (fun m _ => by
          simpa only [Nat.cast_sub hwn] using! sns2Order_cold_entry_le s m (n - w))
      _ = _ := by
        rw [hnadd]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hover := hover w hw
  have hmain :
      (eulerProduct⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (w + 2)) *
          (2 : ℝ) ^ ((halfDegree w : ℝ) / 4 + 1 / 4) *
          (∑ m : PreE7Sns2MenuIndex w,
            sns2OrderNormalized s w m (n - w) / preE7Sns2MenuNormalizer m)) *
        (2 : ℝ) ^ (-(w : ℝ) * ((n : ℝ) - w) / 80 - (w : ℝ) ^ 2 / 80 + 2) ≤
      (2 : ℝ) ^ ((1 / 100 : ℝ) * w * n / 16) *
        (2 : ℝ) ^ (-(w : ℝ) * ((n : ℝ) - w) / 80 - (w : ℝ) ^ 2 / 80 + 2) :=
    mul_le_mul_of_nonneg_right hover (by positivity)
  apply hsum.trans
  calc
    _ ≤ (2 : ℝ) ^ ((1 / 100 : ℝ) * w * n / 16) *
        (2 : ℝ) ^ (-(w : ℝ) * (n - w) / 80 - (w : ℝ) ^ 2 / 80 + 2) := hmain
    _ = (2 : ℝ) ^ ((1 / 100 : ℝ) * w * n / 16 +
        (-(w : ℝ) * (n - w) / 80 - (w : ℝ) ^ 2 / 80 + 2)) :=
      (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have hwnR : (0 : ℝ) ≤ w * n := by positivity
      have hlarge : (3200 : ℝ) ≤ 3 * w * n := by
        have hw5 : (5 : ℝ) ≤ w := by exact_mod_cast hww.1
        have hn214 : (214 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      nlinarith)

/-- The weighted `SNS2` cold row decays over all widths. -/
noncomputable def sns2OrderCold_orderForwardEstimate (s : ℕ)
    (hmass : PreE7Sns2NormalizedMenuMassBound) :
    OrderForwardEstimate s (fun n => ∑ b ∈ Finset.range n,
      weightedGrowingColdRow s 5 (sns2OrderT s) (fun w m => preE7Sns2MenuNormalizer (w := w) m)
        (fun w m => preE7Sns2MenuSlope (w := w) m) n b * orderMomentRatio s b) := by
  refine OrderForwardEstimate.ofRow
    (weightedGrowingColdRow s 5 (sns2OrderT s) (fun w m => preE7Sns2MenuNormalizer (w := w) m)
      (fun w m => preE7Sns2MenuSlope (w := w) m)) 0
    (fun n b => weightedGrowingColdRow_nonneg s 5 _ _ _
      (fun _ m b => sns2OrderT_nonneg s m b) (fun _ m => preE7Sns2MenuNormalizer_pos m) n b)
    (fun n _ => le_rfl) ⟨2, 1 / 20, by norm_num, by norm_num, ?_⟩
  filter_upwards [sns2OrderColdWidthSum_le s hmass, eventually_ge_atTop 214] with n hwidth hn
  have hsum := weightedGrowingColdRow_weighted_sum s 5 (by omega) (sns2OrderT s)
    (fun w m => preE7Sns2MenuNormalizer (w := w) m) (fun w m => preE7Sns2MenuSlope (w := w) m)
    (fun _ => 1) n
  simp only [mul_one] at hsum
  rw [hsum]
  let x : ℝ := (2 : ℝ) ^ (-(n : ℝ) / 100)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hxhalf : x ≤ 1 / 2 := by
    dsimp [x]
    calc
      (2 : ℝ) ^ (-(n : ℝ) / 100) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have hnR : (100 : ℝ) ≤ n := by exact_mod_cast (by omega : 100 ≤ n)
          linarith)
      _ = 1 / 2 := by norm_num [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have hx1 : x < 1 := hxhalf.trans_lt (by norm_num)
  have htotal : (∑ w ∈ Finset.Ico 5 (n + 1),
      weightedGrowingColdWidthSum s (n - w) w (sns2OrderT s w)
        (fun m => preE7Sns2MenuNormalizer (w := w) m)
        (fun m => preE7Sns2MenuSlope (w := w) m)) ≤ ∑ w ∈ Finset.Ico 5 (n + 1), x ^ w := by
    apply Finset.sum_le_sum
    intro w hw
    calc
      _ ≤ (2 : ℝ) ^ (-(w : ℝ) * n / 100) := hwidth w hw
      _ = x ^ w := by
        dsimp [x]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
  have hgeom := geom_sum_Ico_le_of_lt_one (x := x) (m := 5) (n := n + 1) hx0 hx1
  have hden : (1 - x)⁻¹ ≤ 2 := by
    have hhalf : (1 / 2 : ℝ) ≤ 1 - x := by linarith
    have hpos : 0 < 1 - x := sub_pos.mpr hx1
    rw [inv_le_iff_one_le_mul₀' hpos]
    nlinarith
  calc
    _ ≤ ∑ w ∈ Finset.Ico 5 (n + 1), x ^ w := htotal
    _ ≤ x ^ 5 / (1 - x) := hgeom
    _ = x ^ 5 * (1 - x)⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ x ^ 5 * 2 := mul_le_mul_of_nonneg_left hden (pow_nonneg hx0 _)
    _ = 2 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * n) := by
      dsimp [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring_nf

/-! ### The exceptional rows -/

/-- The exceptional total of the count decays like `2^{-n²/100000}`. -/
theorem sns2Hot_total_quadratic
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (hmass : PreE7Sns2NormalizedMenuMassBound) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      growingQuotientExceptionalTotal 5 (fun w i => preE7Sns2MenuExceptional (w := w) i) n ≤
        K * (2 : ℝ) ^ (-(1 / 100000 : ℝ) * (n : ℝ) ^ 2) := by
  obtain ⟨K, hK, hentry⟩ := sns2_hot_entry_le hcoarse
  have hoverhead := growingMenuMass_hot_overhead (ρ := (1 / 100 : ℝ)) 5
    (fun w i => preE7Sns2NormalizedCoefficient (w := w) i)
    (fun w i => preE7Sns2MenuNormalizer (w := w) i) (by norm_num)
    (fun _ i b => preE7Sns2NormalizedCoefficient_nonneg i b)
    (fun _ i => preE7Sns2MenuNormalizer_pos i) hmass
  refine ⟨K, hK, ?_⟩
  filter_upwards [hentry, hoverhead] with n hent hover
  have hsum : growingQuotientExceptionalTotal 5
      (fun w i => preE7Sns2MenuExceptional (w := w) i) n ≤
      K * (eulerProduct⁻¹ * (((n + 1 : ℕ) : ℝ) ^ n) *
          (2 : ℝ) ^ (5 * (n : ℝ) / 8 + 1 / 4) *
          (∑ w ∈ Finset.Ico 5 (n + 1), ∑ i : PreE7Sns2MenuIndex w,
            preE7Sns2NormalizedCoefficient i (n - w) / preE7Sns2MenuNormalizer i)) *
        (2 : ℝ) ^ (-((n : ℝ) ^ 2) / 50000) := by
    unfold growingQuotientExceptionalTotal
    calc
      _ ≤ ∑ w ∈ Finset.Ico 5 (n + 1), ∑ i : PreE7Sns2MenuIndex w,
          K * (eulerProduct⁻¹ * (((n + 1 : ℕ) : ℝ) ^ n) *
              (2 : ℝ) ^ (5 * (n : ℝ) / 8 + 1 / 4) *
              (preE7Sns2NormalizedCoefficient i (n - w) / preE7Sns2MenuNormalizer i)) *
            (2 : ℝ) ^ (-((n : ℝ) ^ 2) / 50000) :=
        Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun i _ => hent w hw i
      _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
  have hquad : (1 / 100 : ℝ) ^ 2 * (n : ℝ) ^ 2 / 16 + -((n : ℝ) ^ 2) / 50000 ≤
      -(1 / 100000 : ℝ) * (n : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (n : ℝ)]
  calc
    _ ≤ _ := hsum
    _ ≤ K * (2 : ℝ) ^ ((1 / 100 : ℝ) ^ 2 * (n : ℝ) ^ 2 / 16) *
        (2 : ℝ) ^ (-((n : ℝ) ^ 2) / 50000) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hover hK.le) (by positivity)
    _ = K * (2 : ℝ) ^ ((1 / 100 : ℝ) ^ 2 * (n : ℝ) ^ 2 / 16 + -((n : ℝ) ^ 2) / 50000) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hquad) hK.le

/-- One weighted exceptional entry is at most `((n+1)^n)^{2s}` times that of the count. -/
theorem sns2OrderX_le (s : ℕ) {n w : ℕ} (hwn : w ≤ n) (m : PreE7Sns2MenuIndex w) :
    sns2OrderX s w m (n - w) ≤
      (((n + 1 : ℕ) : ℝ) ^ n) ^ (2 * s) * preE7Sns2MenuExceptional m (n - w) := by
  have hle := (preE7Sns2MenuCertificate m).orderExceptional_le s (n - w)
  have hX0 := (preE7Sns2MenuCertificate m).orderExceptional_nonneg s (n - w)
  have hcard : (0 : ℝ) < Nat.card (preE7NonPairAction w m.1) := by exact_mod_cast Nat.card_pos
  have hfac0 : (0 : ℝ) < ((n - w).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hc : (0 : ℝ) < (Nat.card (preE7NonPairAction w m.1) : ℝ) ^ s *
      ((n - w).factorial : ℝ) ^ s := by positivity
  have hold : 0 ≤ preE7Sns2MenuExceptional m (n - w) := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg hc hneg
    unfold preE7Sns2MenuExceptional at hneg this
    linarith
  have hU : (Nat.card (preE7NonPairAction w m.1) : ℝ) ^ s ≤ (((n + 1 : ℕ) : ℝ) ^ n) ^ s := by
    calc
      _ ≤ (w : ℝ) ^ (w * s) := card_pow_le_width_pow _ s
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ (w * s) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : w ≤ n + 1)) _
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ (n * s) :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n + 1))
          (Nat.mul_le_mul_right s hwn)
      _ = _ := by rw [pow_mul]
  have hfac : ((n - w).factorial : ℝ) ^ s ≤ (((n + 1 : ℕ) : ℝ) ^ n) ^ s := by
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    have h : (n - w).factorial ≤ (n + 1) ^ n :=
      (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
    exact_mod_cast h
  have hM : (Nat.card (preE7NonPairAction w m.1) : ℝ) ^ s * ((n - w).factorial : ℝ) ^ s ≤
      (((n + 1 : ℕ) : ℝ) ^ n) ^ (2 * s) := by
    rw [two_mul, pow_add]
    exact mul_le_mul hU hfac (by positivity) (by positivity)
  calc
    sns2OrderX s w m (n - w) ≤ (Nat.card (preE7NonPairAction w m.1) : ℝ) ^ s *
        ((n - w).factorial : ℝ) ^ s * preE7Sns2MenuExceptional m (n - w) := hle
    _ ≤ _ := mul_le_mul_of_nonneg_right hM hold

/-- The weighted exceptional total of the `SNS2` menu decays. -/
noncomputable def sns2OrderHot_exponentialScalarBound (s : ℕ)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (hmass : PreE7Sns2NormalizedMenuMassBound) :
    ExponentialScalarBound (growingQuotientExceptionalTotal 5 (sns2OrderX s)) := by
  let h := sns2Hot_total_quadratic hcoarse hmass
  exact exponentialScalarBound_of_succPow_quadratic (2 * s) (Classical.choose_spec h).1.le
    (by norm_num)
    (Filter.Eventually.of_forall fun n => by
      unfold growingQuotientExceptionalTotal
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w hw => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      exact sns2OrderX_le s (by have := Finset.mem_Ico.mp hw; omega) m)
    (Classical.choose_spec h).2

end SymmetricSubgroupAsymptotics.OrderMoments

end
