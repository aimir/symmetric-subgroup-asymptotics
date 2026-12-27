import SymmetricSubgroupAsymptotics.ConjugacyClasses.LargeResidualClassRows
import SymmetricSubgroupAsymptotics.OrderMoments.LargeResidualOrderEstimate

/-!
# The large residual sector against the class benchmark

The class form of `LargeResidualOrderSecondary` and `LargeResidualOrderEstimate`. The class ratio
of the large residual set has a class forward estimate (`largeClassRatio_classForwardEstimate`).

The tail and exceptional rows split into those of the `SNS2` entries and the rest. Outside `SNS2`
the tail rows have the gap of the generic cold row and a mass bound with no divisor, and the
exceptional scalars decay and vanish above width `12288`. The `SNS2` tail rows keep the
quarter-square cost of the quotient in the exponent, as for the order moments. The class
exceptional scalar of an `SNS2` action is at most `|U|^s |N(U)| (b!)^{s+1}` times that of the count,
whose total decays like `2^{-c n²}`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

open OrderMoments Non2UnipotentPrefixFiniteMenu OrderFrontierClosure

attribute [local instance] subgroupFinite

/-! ### The `SNS2` rows -/

/-- The normalized `SNS2` menu with the class weight has the growing mass bound with no
divisor. -/
theorem sns2ClassNormalized_mass (s : ℕ) (hmass : PreE7Sns2NormalizedMenuMassBound) :
    GrowingMenuMassBound 5 (sns2OrderNormalized s) (fun _ _ => (1 : ℝ)) := by
  have h := growingMenuMassBound_classCoefficient (ι := PreE7Sns2MenuIndex) 5 (by omega)
    (fun w m => preE7Sns2NormalizedCoefficient (w := w) m)
    (fun w m => preE7Sns2MenuNormalizer (w := w) m)
    (fun w m => (Nat.card (preE7NonPairAction w m.1) : ℝ)) s
    (fun _ m b => preE7Sns2NormalizedCoefficient_nonneg m b)
    (fun _ m => preE7Sns2MenuNormalizer_pos m)
    (fun _ m => by
      unfold preE7Sns2MenuNormalizer
      exact card_subgroup_le_width_pow _)
    (fun _ _ => Nat.cast_nonneg _) (fun _ _ => card_subgroup_le_width_pow _) hmass
  exact growingMenuMassBound_of_le 5 (by omega)
    (fun w m b => (Nat.card (preE7NonPairAction w m.1) : ℝ) ^ s *
      preE7Sns2NormalizedCoefficient m b)
    (sns2OrderNormalized s) (fun _ _ => (1 : ℝ)) (weightedPointingConstant s) 0
    (weightedPointingConstant_nonneg s)
    (fun _ m b => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) s)
      (preE7Sns2NormalizedCoefficient_nonneg m b))
    (fun _ _ => one_pos)
    (fun w m b => by
      unfold sns2OrderNormalized
      simp) h

/-- One class `SNS2` cold entry, with the quarter-square cost of the quotient inside the
exponent. -/
theorem sns2Class_cold_entry_le (s : ℕ) {w : ℕ} (m : PreE7Sns2MenuIndex w) (b : ℕ) :
    classWidthColdKernel s b w (sns2OrderT s w m b) (preE7Sns2MenuSlope m) ≤
      (eulerProduct⁻¹ ^ 2 * (((b + w + 1 : ℕ) : ℝ) ^ (w + 2)) *
          (2 : ℝ) ^ ((halfDegree w : ℝ) / 4 + 1 / 4) * sns2OrderNormalized s w m b) *
        (2 : ℝ) ^ (-(w : ℝ) * b / 80 - (w : ℝ) ^ 2 / 80 + 2) := by
  have hT := sns2OrderT_nonneg s m b
  have hkernel := classWidthColdKernel_quadratic_le s b w hT (α := preE7Sns2MenuSlope m)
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
      (2 : ℝ) ^ ((halfDegree w : ℝ) / 4 + 1 / 4) * sns2OrderNormalized s w m b :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr euler_positive.le) 2)
      (by positivity)) (by positivity)) (sns2OrderNormalized_nonneg s m b)
  calc
    _ ≤ _ := hkernel
    _ = eulerProduct⁻¹ ^ 2 * (((b + w + 1 : ℕ) : ℝ) ^ (w + 2)) * sns2OrderNormalized s w m b *
          ((2 : ℝ) ^ (-(halfDegree w : ℝ) * b / 4 - (halfDegree w : ℝ) ^ 2 / 4 +
              (halfDegree w : ℝ) / 4 + 1 / 4 + preE7Sns2MenuSlope m * b) *
            (2 : ℝ) ^ (((preE7Sns2MenuCertificate m).quotientRank : ℝ) ^ 2 / 4)) := by
      rw [hTeq]
      unfold sns2OrderNormalized
      ring
    _ = (eulerProduct⁻¹ ^ 2 * (((b + w + 1 : ℕ) : ℝ) ^ (w + 2)) *
          (2 : ℝ) ^ ((halfDegree w : ℝ) / 4 + 1 / 4) * sns2OrderNormalized s w m b) *
        (2 : ℝ) ^ (-(halfDegree w : ℝ) * b / 4 - (halfDegree w : ℝ) ^ 2 / 4 +
          preE7Sns2MenuSlope m * b +
          ((preE7Sns2MenuCertificate m).quotientRank : ℝ) ^ 2 / 4) := by
      rw [hsplit]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow hP

/-- Once the menu overhead is absorbed, every class `SNS2` width loses at least `w n / 100`. -/
theorem sns2ClassColdWidthSum_le (s : ℕ) (hmass : PreE7Sns2NormalizedMenuMassBound) :
    ∀ᶠ n : ℕ in atTop, ∀ w, w ∈ Finset.Ico 5 (n + 1) →
      classGrowingColdWidthSum s (n - w) w (sns2OrderT s w)
          (fun m => preE7Sns2MenuSlope (w := w) m) ≤
        (2 : ℝ) ^ (-(w : ℝ) * n / 100) := by
  have hoverhead := growingMenuMass_cold_overhead (ι := PreE7Sns2MenuIndex) 5
    (sns2OrderNormalized s) (fun _ _ => (1 : ℝ))
    (show (0 : ℝ) < 1 / 100 by norm_num) (by omega)
    (fun _ m b => sns2OrderNormalized_nonneg s m b)
    (fun _ _ => one_pos) (sns2ClassNormalized_mass s hmass)
  filter_upwards [hoverhead, eventually_ge_atTop 214] with n hover hn
  intro w hw
  have hww := Finset.mem_Ico.mp hw
  have hwn : w ≤ n := by omega
  have hnadd : n - w + w = n := Nat.sub_add_cancel hwn
  have hsum :
      classGrowingColdWidthSum s (n - w) w (sns2OrderT s w)
          (fun m => preE7Sns2MenuSlope (w := w) m) ≤
        (eulerProduct⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (w + 2)) *
            (2 : ℝ) ^ ((halfDegree w : ℝ) / 4 + 1 / 4) *
            (∑ m : PreE7Sns2MenuIndex w, sns2OrderNormalized s w m (n - w))) *
          (2 : ℝ) ^ (-(w : ℝ) * (n - w) / 80 - (w : ℝ) ^ 2 / 80 + 2) := by
    unfold classGrowingColdWidthSum
    calc
      _ ≤ ∑ m : PreE7Sns2MenuIndex w,
          (eulerProduct⁻¹ ^ 2 * (((n - w + w + 1 : ℕ) : ℝ) ^ (w + 2)) *
              (2 : ℝ) ^ ((halfDegree w : ℝ) / 4 + 1 / 4) * sns2OrderNormalized s w m (n - w)) *
            (2 : ℝ) ^ (-(w : ℝ) * (n - w) / 80 - (w : ℝ) ^ 2 / 80 + 2) :=
        Finset.sum_le_sum (fun m _ => by
          simpa only [Nat.cast_sub hwn] using! sns2Class_cold_entry_le s m (n - w))
      _ = _ := by
        rw [hnadd]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hover := hover w hw
  simp only [div_one] at hover
  have hmain :
      (eulerProduct⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (w + 2)) *
          (2 : ℝ) ^ ((halfDegree w : ℝ) / 4 + 1 / 4) *
          (∑ m : PreE7Sns2MenuIndex w, sns2OrderNormalized s w m (n - w))) *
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

/-- The class `SNS2` cold row decays over all widths. -/
noncomputable def sns2ClassCold_classForwardEstimate (s : ℕ)
    (hmass : PreE7Sns2NormalizedMenuMassBound) :
    ClassForwardEstimate s (fun n => ∑ b ∈ Finset.range n,
      classGrowingColdRow s 5 (sns2OrderT s) (fun w m => preE7Sns2MenuSlope (w := w) m) n b *
        classMomentRatio s b) := by
  refine ClassForwardEstimate.ofRow
    (classGrowingColdRow s 5 (sns2OrderT s) (fun w m => preE7Sns2MenuSlope (w := w) m)) 0
    (fun n b => classGrowingColdRow_nonneg s 5 _ _ (fun _ m b => sns2OrderT_nonneg s m b) n b)
    (fun n _ => le_rfl) ⟨2, 1 / 20, by norm_num, by norm_num, ?_⟩
  filter_upwards [sns2ClassColdWidthSum_le s hmass, eventually_ge_atTop 214] with n hwidth hn
  have hsum := classGrowingColdRow_weighted_sum s 5 (by omega) (sns2OrderT s)
    (fun w m => preE7Sns2MenuSlope (w := w) m) (fun _ => 1) n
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
      classGrowingColdWidthSum s (n - w) w (sns2OrderT s w)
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

/-- The class exceptional scalar of an `SNS2` action. -/
def sns2ClassX (s w : ℕ) (m : PreE7Sns2MenuIndex w) (b : ℕ) : ℝ :=
  (Nat.card (preE7NonPairAction w m.1) : ℝ) ^ s *
    ((b.factorial : ℝ) ^ s * (preE7Sns2MenuCertificate m).hotTerm b) / classBenchmark s (b + w)

/-- One class exceptional entry is at most `((n+1)^n)^{2s+2}` times that of the count. -/
theorem sns2ClassX_le (s : ℕ) {n w : ℕ} (hwn : w ≤ n) (m : PreE7Sns2MenuIndex w) :
    sns2ClassX s w m (n - w) ≤
      (((n + 1 : ℕ) : ℝ) ^ n) ^ (2 * s + 2) * preE7Sns2MenuExceptional m (n - w) := by
  have hA := preE7ActionNormalizer_pos w m.1
  have hhot := (preE7Sns2MenuCertificate m).hotTerm_nonneg (n - w)
  have hcard : (0 : ℝ) ≤ (Nat.card (preE7NonPairAction w m.1) : ℝ) ^ s := by positivity
  have hle := classExceptional_le s (n - w) w hcard hA hhot
  have hexc : preE7Sns2MenuExceptional m (n - w) =
      growingQuotientNormalizedPointing (n - w) w (preE7ActionNormalizer w m.1) *
        (preE7Sns2MenuCertificate m).hotTerm (n - w) := rfl
  have hpoint : 0 ≤ growingQuotientNormalizedPointing (n - w) w (preE7ActionNormalizer w m.1) := by
    unfold growingQuotientNormalizedPointing
    have := exactBenchmark_pos (n - w + w)
    positivity
  have hexc0 : 0 ≤ preE7Sns2MenuExceptional m (n - w) := by
    rw [hexc]
    exact mul_nonneg hpoint hhot
  have hN1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  have hwpow : (w : ℝ) ^ w ≤ ((n + 1 : ℕ) : ℝ) ^ n :=
    calc
      (w : ℝ) ^ w ≤ ((n + 1 : ℕ) : ℝ) ^ w :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : w ≤ n + 1)) _
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ n := pow_le_pow_right₀ hN1 hwn
  have hU : (Nat.card (preE7NonPairAction w m.1) : ℝ) ^ s ≤ (((n + 1 : ℕ) : ℝ) ^ n) ^ s :=
    pow_le_pow_left₀ (Nat.cast_nonneg _)
      ((card_subgroup_le_width_pow _).trans hwpow) s
  have hAle : preE7ActionNormalizer w m.1 ≤ ((n + 1 : ℕ) : ℝ) ^ n := by
    unfold preE7ActionNormalizer
    exact (card_subgroup_le_width_pow _).trans hwpow
  have hfac : ((n - w).factorial : ℝ) ^ (s + 1) ≤ (((n + 1 : ℕ) : ℝ) ^ n) ^ (s + 1) := by
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    have h : (n - w).factorial ≤ (n + 1) ^ n :=
      (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
    exact_mod_cast h
  have hM : (Nat.card (preE7NonPairAction w m.1) : ℝ) ^ s * preE7ActionNormalizer w m.1 *
      ((n - w).factorial : ℝ) ^ (s + 1) ≤ (((n + 1 : ℕ) : ℝ) ^ n) ^ (2 * s + 2) := by
    have heq : (((n + 1 : ℕ) : ℝ) ^ n) ^ (2 * s + 2) =
        (((n + 1 : ℕ) : ℝ) ^ n) ^ s * ((n + 1 : ℕ) : ℝ) ^ n *
          (((n + 1 : ℕ) : ℝ) ^ n) ^ (s + 1) := by
      ring
    rw [heq]
    exact mul_le_mul (mul_le_mul hU hAle hA.le (by positivity)) hfac (by positivity)
      (by positivity)
  calc
    sns2ClassX s w m (n - w) ≤ ((Nat.card (preE7NonPairAction w m.1) : ℝ) ^ s *
        preE7ActionNormalizer w m.1) *
        (growingQuotientNormalizedPointing (n - w) w (preE7ActionNormalizer w m.1) *
          (((n - w).factorial : ℝ) ^ (s + 1) * (preE7Sns2MenuCertificate m).hotTerm (n - w))) :=
      hle
    _ = ((Nat.card (preE7NonPairAction w m.1) : ℝ) ^ s * preE7ActionNormalizer w m.1 *
        ((n - w).factorial : ℝ) ^ (s + 1)) * preE7Sns2MenuExceptional m (n - w) := by
      rw [hexc]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hM hexc0

/-- The class exceptional total of the `SNS2` menu decays. -/
noncomputable def sns2ClassHot_exponentialScalarBound (s : ℕ)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (hmass : PreE7Sns2NormalizedMenuMassBound) :
    ExponentialScalarBound (growingQuotientExceptionalTotal 5 (sns2ClassX s)) := by
  let h := sns2Hot_total_quadratic hcoarse hmass
  exact exponentialScalarBound_of_succPow_quadratic (2 * s + 2) (Classical.choose_spec h).1.le
    (by norm_num)
    (Filter.Eventually.of_forall fun n => by
      unfold growingQuotientExceptionalTotal
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w hw => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      exact sns2ClassX_le s (by have := Finset.mem_Ico.mp hw; omega) m)
    (Classical.choose_spec h).2

section Rows

variable (lit : PreE7CharacterLiterature) (Residual : PreE7LargeResidualTerminalData)

/-! ### The split of the secondary rows -/

theorem largeResidual_classSecondary_split (s n : ℕ) :
    classSecondaryError s 3 (largeResidualOrderT lit Residual s)
        (largeResidualClassX lit Residual s) (largeResidualTheta Residual) n =
      classSecondaryError s 3 (largeResidualOuterT lit Residual s)
          (largeResidualOuterClassX lit Residual s) (largeResidualOuterTheta Residual) n +
        classSecondaryError s 3 (largeResidualSns2T lit Residual s)
          (largeResidualSns2ClassX lit Residual s) (largeResidualTheta Residual) n := by
  apply classSecondaryError_split
  · intro w j b
    cases j with
    | sns2 m =>
        change _ = classWidthColdKernel s b w (_ * 0) 0 + _
        rw [mul_zero, classWidthColdKernel_zero, zero_add]
        rfl
    | ordinary a =>
        change _ = _ + classWidthColdKernel s b w 0 _
        rw [classWidthColdKernel_zero, add_zero]
        rfl
    | b6 a =>
        change _ = _ + classWidthColdKernel s b w 0 _
        rw [classWidthColdKernel_zero, add_zero]
        rfl
    | y1 a =>
        change _ = _ + classWidthColdKernel s b w 0 _
        rw [classWidthColdKernel_zero, add_zero]
        rfl
    | terminal t =>
        change _ = _ + classWidthColdKernel s b w 0 _
        rw [classWidthColdKernel_zero, add_zero]
        rfl
  · intro w j b
    cases j with
    | sns2 m => exact (zero_add _).symm
    | ordinary a => exact (add_zero _).symm
    | b6 a => exact (add_zero _).symm
    | y1 a => exact (add_zero _).symm
    | terminal t => exact (add_zero _).symm

/-! ### The rows outside `SNS2` -/

/-- The tail coefficients outside `SNS2` have the growing menu mass bound with no divisor. -/
theorem largeResidual_outerClassMass (s : ℕ)
    (hLMM : LucchiniMenegazzoMorigiTransitiveCountInput) :
    GrowingMenuMassBound 3 (largeResidualOuterT lit Residual s) (fun _ _ => (1 : ℝ)) :=
  growingMenuMassBound_classCoefficient 3 (by omega) (largeResidualOuterBaseT lit Residual)
    largeResidualA (fun w j => (Nat.card (preE7LargeResidualOrderAction w j) : ℝ)) s
    (largeResidualOuterBaseT_nonneg lit Residual) largeResidualA_pos largeResidualA_le_width_pow
    (fun _ _ => Nat.cast_nonneg _) (fun _ _ => card_subgroup_le_width_pow _)
    (growingMenuMassBound_of_subquadraticLinearLogSquared (by omega) _ _
      (largeResidualOuterBaseT_nonneg lit Residual) largeResidualA_one_le
      (preE7LargeResidualOrderIndex_subquadratic hLMM)
      (subquadraticNumeratorBound_of_rowGrowth 12288 _ (largeResidualOuter_growth lit Residual)))

/-- The class secondary rows outside `SNS2` decay. -/
noncomputable def largeResidual_outerClassSecondary (s : ℕ)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (hLMM : LucchiniMenegazzoMorigiTransitiveCountInput) :
    ClassForwardEstimate s (classSecondaryError s 3 (largeResidualOuterT lit Residual s)
      (largeResidualOuterClassX lit Residual s) (largeResidualOuterTheta Residual)) :=
  classSecondary_classForwardEstimate s (ρ := preE7CharacterRho) 3 _ _ _
    (by norm_num [preE7CharacterRho]) (by norm_num [preE7CharacterRho]) (by omega)
    (fun w j b => mul_nonneg (by positivity) (largeResidualOuterBaseT_nonneg lit Residual w j b))
    (largeResidualOuter_gap lit Residual) (largeResidual_outerClassMass lit Residual s hLMM)
    (exponentialScalarBound_growingQuotientExceptionalTotal 3 12288
      (largeResidualOuterClassX lit Residual s)
      (largeResidualOuterClass_exceptional lit Residual s hcoarse)
      (largeResidualOuterClass_exceptional_support lit Residual s))

/-! ### The `SNS2` rows -/

theorem largeResidual_sns2ClassSecondary_eq (s n : ℕ) :
    classSecondaryError s 3 (largeResidualSns2T lit Residual s)
        (largeResidualSns2ClassX lit Residual s) (largeResidualTheta Residual) n =
      (∑ b ∈ Finset.range n, classGrowingColdRow s 5 (sns2OrderT s)
          (fun w m => preE7Sns2MenuSlope (w := w) m) n b * classMomentRatio s b) +
        growingQuotientExceptionalTotal 5 (sns2ClassX s) n := by
  unfold classSecondaryError
  rw [classGrowingColdRow_weighted_sum s 3 (by omega) _ _ (classMomentRatio s) n,
    classGrowingColdRow_weighted_sum s 5 (by omega) _ _ (classMomentRatio s) n]
  congr 1
  · unfold classGrowingColdWidthSum
    simp only [Finset.sum_mul]
    exact sum_largeResidual_sns2 (by norm_num)
      (fun w j => classWidthColdKernel s (n - w) w (largeResidualSns2T lit Residual s w j (n - w))
        (largeResidualTheta Residual w j) * classMomentRatio s (n - w))
      (fun w j hj => by
        cases j with
        | sns2 m => exact absurd rfl (hj m)
        | ordinary a =>
            change classWidthColdKernel s (n - w) w 0 _ * _ = 0
            rw [classWidthColdKernel_zero, zero_mul]
        | b6 a =>
            change classWidthColdKernel s (n - w) w 0 _ * _ = 0
            rw [classWidthColdKernel_zero, zero_mul]
        | y1 a =>
            change classWidthColdKernel s (n - w) w 0 _ * _ = 0
            rw [classWidthColdKernel_zero, zero_mul]
        | terminal t =>
            change classWidthColdKernel s (n - w) w 0 _ * _ = 0
            rw [classWidthColdKernel_zero, zero_mul])
  · unfold growingQuotientExceptionalTotal
    exact sum_largeResidual_sns2 (by norm_num)
      (fun w j => largeResidualSns2ClassX lit Residual s w j (n - w))
      (fun w j hj => by
        cases j with
        | sns2 m => exact absurd rfl (hj m)
        | ordinary a => rfl
        | b6 a => rfl
        | y1 a => rfl
        | terminal t => rfl)

/-- The class secondary rows of the `SNS2` entries decay. -/
noncomputable def largeResidual_sns2ClassSecondary (s : ℕ)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (hmass : PreE7Sns2NormalizedMenuMassBound) :
    ClassForwardEstimate s (classSecondaryError s 3 (largeResidualSns2T lit Residual s)
      (largeResidualSns2ClassX lit Residual s) (largeResidualTheta Residual)) :=
  ClassForwardEstimate.of_le
    (ClassForwardEstimate.add (sns2ClassCold_classForwardEstimate s hmass)
      (ExponentialScalarBound.toClassForwardEstimate s
        (sns2ClassHot_exponentialScalarBound s hcoarse hmass)))
    0 (fun n _ => le_of_eq (largeResidual_sns2ClassSecondary_eq lit Residual s n))

/-- All class secondary rows of the catalogue decay. -/
noncomputable def largeResidual_classSecondary (s : ℕ)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (hLMM : LucchiniMenegazzoMorigiTransitiveCountInput)
    (hmass : PreE7Sns2NormalizedMenuMassBound) :
    ClassForwardEstimate s (classSecondaryError s 3 (largeResidualOrderT lit Residual s)
      (largeResidualClassX lit Residual s) (largeResidualTheta Residual)) :=
  ClassForwardEstimate.of_le
    (ClassForwardEstimate.add (largeResidual_outerClassSecondary lit Residual s hcoarse hLMM)
      (largeResidual_sns2ClassSecondary lit Residual s hcoarse hmass))
    0 (fun n _ => le_of_eq (largeResidual_classSecondary_split lit Residual s n))

end Rows

/-! ### The sector -/

/-- The class ratio of the large residual set. -/
def largeClassRatio (s n : ℕ) : ℝ :=
  familyClassSum s (PreE7NoPairNoC3LargeResidualSubgroupSet n) / classBenchmark s n

/-- The large residual sector against the class benchmark, from terminal data. -/
noncomputable def largeClassRatio_classForwardEstimate_of_terminal (s : ℕ)
    (lit : PreE7CharacterLiterature) (Residual : PreE7LargeResidualTerminalData)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (hLMM : LucchiniMenegazzoMorigiTransitiveCountInput)
    (hmass : PreE7Sns2NormalizedMenuMassBound) :
    ClassForwardEstimate s (largeClassRatio s) :=
  growingQuotientAdditive_classForwardEstimate_of_secondary s (largeClassRatio s)
    (ρ := preE7CharacterRho) 3
    (largeResidualOrderD Residual s) (largeResidualOrderT lit Residual s)
    (largeResidualClassX lit Residual s) (largeResidualV Residual)
    (largeResidualEta Residual) (largeResidualDelta Residual) (largeResidualCutoff Residual)
    (largeResidualAlpha Residual) (largeResidualTheta Residual)
    (by norm_num [preE7CharacterRho]) (by norm_num [preE7CharacterRho]) (by omega)
    (largeResidualOrderD_nonneg Residual s)
    (largeResidual_parameterBound Residual) (largeResidual_classMainMass Residual hLMM s) hcoarse
    (largeResidual_classSecondary lit Residual s hcoarse hLMM hmass)
    (classGrowingAdditivePhysicalBound_of_local s (largeClassRatio s) 3 (by omega)
      PreE7NoPairNoC3LargeResidualSubgroupSet preE7LargeResidualOrderAction
      preE7LargeResidualOrderPredicate _ _ _ _ _ _ _ _ _
      (Filter.Eventually.of_forall fun _ => le_rfl)
      preE7LargeResidualOrder_physical_cover
      (largeResidual_classLocal_bound lit Residual s))

/-- The large residual sector against the class benchmark. -/
noncomputable def largeClassRatio_classForwardEstimate (s : ℕ)
    (lit : PreE7CharacterLiterature) (hgen : PermutationSubgroupGeneratorBound)
    (hM4 : GlobalMarkedC4MomentBound) (hOuter : SemisimpleOuterFactorPermutationBound)
    (D : LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7PrimitiveComponentExhaustionData)
    (hLMM : LucchiniMenegazzoMorigiTransitiveCountInput)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (hFS : FusariSpigaBinaryNormalSubgroupInput) :
    ClassForwardEstimate s (largeClassRatio s) :=
  largeClassRatio_classForwardEstimate_of_terminal s lit
    (largeResidualTerminalData lit hgen hM4 hOuter D) hcoarse hLMM
    (preE7Sns2_normalizedMenuMass hFS hOuter hLMM)

end SymmetricSubgroupAsymptotics

end
