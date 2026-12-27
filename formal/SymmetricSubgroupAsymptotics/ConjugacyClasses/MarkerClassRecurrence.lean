module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.MarkerClassSums
public import SymmetricSubgroupAsymptotics.OrderMoments.MarkerWeightedKernel

@[expose] public section

/-!
# The positive-defect marker family in the class recurrence

The class form of `MarkerOrderRecurrence`. The class marker kernel (`classProfileKernel`) is
the order-weighted kernel with the class coefficients `C~`, and with the marker weight replaced
by `2^q` times the allocation sum `g! markerProfileSum`. The labelled bound used only that the
marker weight is at most one, so the class kernel is at most `2^q g!` times the same bound
(`classProfileKernel_le`). Since `q ≤ g ≤ 2D + 1`, the extra factor is at most `(N+2)^{6D}`, and
the row still decays like `2^{-N/10}` (`eventually_both_parities`), with the logarithmic constant
`(37 + 3s + s²)/log 2`. The positive-defect family, divided by the class benchmark, is at most
the row against the class moment ratios of smaller degrees
(`positiveClassFamily_div_benchmark_le_row`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical
attribute [local instance] Fintype.ofFinite

namespace SymmetricSubgroupAsymptotics.MarkerClassKernel

open MarkerGeometry RepeatedMarkerAllocationWeights RepeatedMarkerProfileBound OrderMoments

local instance defectFibreFinite (N ε D : ℕ) : Finite (DefectFibre N ε D) :=
  Finite.of_injective profileCode profileCode_injective

/-- The bound of `MarkerKernel.kernel_shape_le` without the marker weight. -/
theorem classKernel_shape_le {N ε : ℕ} (P : Parameters N ε) (A c G : ℝ) (hA : 0 ≤ A)
    (hc0 : 0 ≤ c) (hG0 : 0 ≤ G)
    (hc : c ≤ (2 * (N : ℝ)) ^ (P.defect + P.repeats))
    (hG : G ≤ A * (eulerProduct⁻¹ ^ 2 * (P.M + 1) *
      (2 : ℝ) ^ (-(N : ℝ) * ((P.defect : ℝ) + P.repeats) / 2 +
        ((P.defect : ℝ) + P.repeats) ^ 2 / 4 + 1 / 4))) :
    c * G * (markerProfileSum (Q := Fin P.q) P.g : ℝ) * (P.M.descFactorial P.q : ℝ) ≤
      A * (eulerProduct⁻¹ ^ 2 * (P.M + 1) * (2 * (N : ℝ)) ^ (P.defect + P.repeats) *
        (N : ℝ) ^ P.q * (2 : ℝ) ^ (-13 * (N : ℝ) * P.defect / 60 + 6 * P.repeats + P.g + 1 / 4)) := by
  have hH : (markerProfileSum (Q := Fin P.q) P.g : ℝ) ≤
      (2 : ℝ) ^ (Real.logb 2 3 * (P.repeats : ℝ) ^ 2 / 4 + 6 * P.repeats + P.g) := by
    simpa only [Fintype.card_fin, Parameters.repeats] using
      markerProfileSum_le_binary (Q := Fin P.q) P.g
  have hM : P.M ≤ N := by have h := P.degree_balance; omega
  have hp : (P.M.descFactorial P.q : ℝ) ≤ (N : ℝ) ^ P.q := by
    exact_mod_cast (Nat.descFactorial_le_pow P.M P.q).trans (Nat.pow_le_pow_left hM P.q)
  have hquad := MarkerQuadraticDeficit.quadratic_le
    (N := (N : ℝ)) (D := (P.defect : ℝ)) (k := (P.repeats : ℝ))
    (lambda := Real.logb 2 3) (by positivity)
    (by exact_mod_cast P.defect_le) (by positivity)
    (by exact_mod_cast P.repeats_le_two_defect)
    (by
      have h : P.repeats + P.defect ≤ N := by
        have hb := P.degree_balance
        omega
      have hr : (P.repeats : ℝ) + P.defect ≤ N := by exact_mod_cast h
      linarith)
    logb_two_three_lt.le
  calc
    _ ≤ ((2 * (N : ℝ)) ^ (P.defect + P.repeats) *
        (A * (eulerProduct⁻¹ ^ 2 * (P.M + 1) *
          (2 : ℝ) ^ (-(N : ℝ) * ((P.defect : ℝ) + P.repeats) / 2 +
            ((P.defect : ℝ) + P.repeats) ^ 2 / 4 + 1 / 4)))) *
        (2 : ℝ) ^ (Real.logb 2 3 * (P.repeats : ℝ) ^ 2 / 4 + 6 * P.repeats + P.g) *
        (N : ℝ) ^ P.q := by
      apply mul_le_mul _ hp (by positivity) (by positivity)
      apply mul_le_mul _ hH (MarkerNormalizedKernel.profile_sum_nonneg _ _) (by positivity)
      exact mul_le_mul hc hG hG0 (by positivity)
    _ = A * (eulerProduct⁻¹ ^ 2 * (P.M + 1) * (2 * (N : ℝ)) ^ (P.defect + P.repeats) *
        (N : ℝ) ^ P.q *
        (2 : ℝ) ^ (MarkerQuadraticDeficit.quadratic N P.defect P.repeats (Real.logb 2 3) +
          6 * P.repeats + P.g + 1 / 4)) := by
      have he : MarkerQuadraticDeficit.quadratic (N : ℝ) P.defect P.repeats (Real.logb 2 3) +
          6 * P.repeats + P.g + 1 / 4 =
          (-(N : ℝ) * ((P.defect : ℝ) + P.repeats) / 2 +
            ((P.defect : ℝ) + P.repeats) ^ 2 / 4 + 1 / 4) +
          (Real.logb 2 3 * (P.repeats : ℝ) ^ 2 / 4 + 6 * P.repeats + P.g) := by
        unfold MarkerQuadraticDeficit.quadratic
        ring
      rw [he, Real.rpow_add (by norm_num : (0 : ℝ) < 2)
        (-(N : ℝ) * ((P.defect : ℝ) + P.repeats) / 2 +
          ((P.defect : ℝ) + P.repeats) ^ 2 / 4 + 1 / 4)
        (Real.logb 2 3 * (P.repeats : ℝ) ^ 2 / 4 + 6 * P.repeats + P.g)]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hA
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith

/-- The class marker kernel. -/
def classProfileKernel (s : ℕ) {N ε : ℕ} (P : Parameters N ε) : ℝ :=
  (3 : ℝ) ^ (s * P.g) *
    ((((classCriticalCoefficient s P.M : ℝ) / (classParityCoefficient s ε N : ℝ)) *
      ((weightedGaussianSum s P.M : ℝ) / (weightedGaussianSum s N : ℝ))) *
      ((2 : ℝ) ^ P.q * (RepeatedMarkerPresentationSum.allocationSum (ι := Fin P.g) P.q : ℝ)) *
      (P.M.descFactorial P.q : ℝ))

theorem classProfileKernel_nonneg (s : ℕ) {N ε : ℕ} (P : Parameters N ε) :
    0 ≤ classProfileKernel s P := by
  have hc : 0 ≤ (classCriticalCoefficient s P.M : ℝ) := by
    exact_mod_cast classCriticalCoefficient_nonneg s P.M
  have ha : 0 ≤ (classParityCoefficient s ε N : ℝ) := by
    exact_mod_cast (classParityCoefficient_pos s ε N).le
  have hg : 0 ≤ (weightedGaussianSum s P.M : ℝ) := by
    exact_mod_cast (weightedGaussianSum_pos s P.M).le
  have hG : 0 ≤ (weightedGaussianSum s N : ℝ) := by
    exact_mod_cast (weightedGaussianSum_pos s N).le
  have hA := MarkerClass.allocationSum_nonneg P.g P.q
  unfold classProfileKernel
  positivity

/-- The class kernel is at most `3^{sg} 2^q g! 2^{s²/4}` times the bound of
`MarkerNormalizedKernel.profileKernel_le`. -/
theorem classProfileKernel_le (s : ℕ) {N ε : ℕ} (P : Parameters N ε) :
    classProfileKernel s P ≤ (3 : ℝ) ^ (s * P.g) * ((2 : ℝ) ^ P.q * (P.g.factorial : ℝ)) *
      ((2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) *
        (eulerProduct⁻¹ ^ 2 * (P.M + 1) * (2 * (N : ℝ)) ^ (P.defect + P.repeats) *
          (N : ℝ) ^ P.q *
          (2 : ℝ) ^ (-13 * (N : ℝ) * P.defect / 60 + 6 * P.repeats + P.g + 1 / 4))) := by
  have hdegree : P.M + (P.defect + P.repeats) = N := by
    have h := P.degree_balance
    omega
  have hreal : (N : ℝ) = (P.M : ℝ) + P.defect + P.repeats := by
    exact_mod_cast P.degree_balance
  have hc := classCoefficient_ratio_le s ε P.M (P.defect + P.repeats)
  rw [hdegree] at hc
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hc' : (classCriticalCoefficient s P.M : ℝ) / (classParityCoefficient s ε N : ℝ) ≤
      (2 * (N : ℝ)) ^ (P.defect + P.repeats) :=
    hc.trans (pow_le_pow_left₀ hN0 (by linarith) _)
  have hG := weightedGaussianRatio_le s P.M (P.defect + P.repeats)
  rw [hdegree] at hG
  have hG' : (weightedGaussianSum s P.M : ℝ) / (weightedGaussianSum s N : ℝ) ≤
      (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * (eulerProduct⁻¹ ^ 2 * (P.M + 1) *
        (2 : ℝ) ^ (-(N : ℝ) * ((P.defect : ℝ) + P.repeats) / 2 +
          ((P.defect : ℝ) + P.repeats) ^ 2 / 4 + 1 / 4)) := by
    apply hG.trans
    rw [mul_left_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    rw [hreal]
    nlinarith [show (0 : ℝ) ≤ s * ((P.defect : ℝ) + P.repeats) by positivity]
  have hshape := classKernel_shape_le P _ _ _ (by positivity)
    (div_nonneg (by exact_mod_cast classCriticalCoefficient_nonneg s P.M)
      (by exact_mod_cast (classParityCoefficient_pos s ε N).le))
    (div_nonneg (by exact_mod_cast (weightedGaussianSum_pos s P.M).le)
      (by exact_mod_cast (weightedGaussianSum_pos s N).le))
    hc' hG'
  have hA : (RepeatedMarkerPresentationSum.allocationSum (ι := Fin P.g) P.q : ℝ) =
      (P.g.factorial : ℝ) * (markerProfileSum (Q := Fin P.q) P.g : ℝ) := by
    have h := RepeatedMarkerPresentationSum.allocationSum_fin_eq P.g P.q
    exact_mod_cast h
  unfold classProfileKernel
  rw [hA]
  have he : (3 : ℝ) ^ (s * P.g) *
      ((((classCriticalCoefficient s P.M : ℝ) / (classParityCoefficient s ε N : ℝ)) *
        ((weightedGaussianSum s P.M : ℝ) / (weightedGaussianSum s N : ℝ))) *
        ((2 : ℝ) ^ P.q * ((P.g.factorial : ℝ) * (markerProfileSum (Q := Fin P.q) P.g : ℝ))) *
        (P.M.descFactorial P.q : ℝ)) =
      (3 : ℝ) ^ (s * P.g) * ((2 : ℝ) ^ P.q * (P.g.factorial : ℝ)) *
        ((classCriticalCoefficient s P.M : ℝ) / (classParityCoefficient s ε N : ℝ) *
          ((weightedGaussianSum s P.M : ℝ) / (weightedGaussianSum s N : ℝ)) *
          (markerProfileSum (Q := Fin P.q) P.g : ℝ) * (P.M.descFactorial P.q : ℝ)) := by
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left hshape (by positivity)

/-- The marker factor `2^q g!`, with `q ≤ g ≤ 2D + 1`, is at most `(N+2)^{6D}`. -/
theorem marker_factor_le (N D : ℕ) (hD : 1 ≤ D) (hDN : D ≤ N) :
    (2 : ℝ) ^ (2 * D + 1) * ((2 * D + 1).factorial : ℝ) ≤ ((N : ℝ) + 2) ^ (6 * D) := by
  have h : 2 ^ (2 * D + 1) * (2 * D + 1).factorial ≤ (N + 2) ^ (6 * D) := by
    calc
      2 ^ (2 * D + 1) * (2 * D + 1).factorial ≤ 2 ^ (2 * D + 1) * (2 * D + 1) ^ (2 * D + 1) :=
        Nat.mul_le_mul_left _ (Nat.factorial_le_pow _)
      _ = (2 * (2 * D + 1)) ^ (2 * D + 1) := (mul_pow _ _ _).symm
      _ ≤ ((N + 2) ^ 2) ^ (2 * D + 1) := Nat.pow_le_pow_left (by nlinarith) _
      _ ≤ ((N + 2) ^ 2) ^ (3 * D) := Nat.pow_le_pow_right (by positivity) (by omega)
      _ = (N + 2) ^ (6 * D) := by
        rw [← pow_mul]
        congr 1
        ring
  exact_mod_cast h

/-- The class kernel summed over one defect fibre. -/
def classDefectKernel (s N ε D : ℕ) : ℝ :=
  ∑ P : DefectFibre N ε D, classProfileKernel s P.val

theorem classDefectKernel_le (s N ε D : ℕ) (hD : 1 ≤ D) (hDN : D ≤ N) :
    classDefectKernel s N ε D ≤
      ((2 * D + 2 : ℕ) : ℝ) ^ 2 * MarkerNormalizedKernel.defectEnvelope N D *
        (((3 : ℝ) ^ (s * (2 * D + 1)) * (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4)) *
          ((N : ℝ) + 2) ^ (6 * D)) := by
  unfold classDefectKernel
  calc
    _ ≤ ∑ _P : DefectFibre N ε D, MarkerNormalizedKernel.defectEnvelope N D *
        (((3 : ℝ) ^ (s * (2 * D + 1)) * (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4)) *
          ((N : ℝ) + 2) ^ (6 * D)) := by
      apply Finset.sum_le_sum
      intro P _
      have hPD : P.val.defect = D := P.property
      have hg := P.val.markers_le
      rw [hPD] at hg
      have hq := P.val.q_le_g
      have h3 : (3 : ℝ) ^ (s * P.val.g) ≤ (3 : ℝ) ^ (s * (2 * D + 1)) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left s hg)
      have hW : (2 : ℝ) ^ P.val.q * (P.val.g.factorial : ℝ) ≤ ((N : ℝ) + 2) ^ (6 * D) := by
        refine le_trans ?_ (marker_factor_le N D hD hDN)
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (hq.trans hg))
          (by exact_mod_cast Nat.factorial_le hg) (by positivity) (by positivity)
      have hE := MarkerKernel.profileBound_le_defectEnvelope P.val (by omega)
      apply (classProfileKernel_le s P.val).trans
      rw [hPD] at hE ⊢
      calc
        _ ≤ ((3 : ℝ) ^ (s * (2 * D + 1)) * ((N : ℝ) + 2) ^ (6 * D)) *
            ((2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) * MarkerNormalizedKernel.defectEnvelope N D) :=
          mul_le_mul (mul_le_mul h3 hW (by positivity) (by positivity))
            (mul_le_mul_of_nonneg_left hE (by positivity)) (by positivity) (by positivity)
        _ = _ := by ring
    _ = (Nat.card (DefectFibre N ε D) : ℝ) * (MarkerNormalizedKernel.defectEnvelope N D *
        (((3 : ℝ) ^ (s * (2 * D + 1)) * (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4)) *
          ((N : ℝ) + 2) ^ (6 * D))) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ _ := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (MarkerNormalizedKernel.defectEnvelope_nonneg N D)
      exact_mod_cast card_defect_fibre_le N ε D

/-- The logarithmic constant of the class row. -/
def classLogarithmicConstant (s : ℕ) : ℝ := (37 + 3 * s + s ^ 2) / Real.log 2

theorem classLogarithmicConstant_nonneg (s : ℕ) : 0 ≤ classLogarithmicConstant s := by
  unfold classLogarithmicConstant
  exact div_nonneg (by positivity) (Real.log_pos (by norm_num)).le

theorem polynomial_as_log_power (s N D : ℕ) :
    ((N : ℝ) + 2) ^ ((37 + 3 * s + s ^ 2) * D) =
      (2 : ℝ) ^ (classLogarithmicConstant s * D * Real.log ((N : ℝ) + 2)) := by
  have he : classLogarithmicConstant s * D * Real.log ((N : ℝ) + 2) =
      Real.logb 2 ((N : ℝ) + 2) * (((37 + 3 * s + s ^ 2) * D : ℕ) : ℝ) := by
    unfold classLogarithmicConstant Real.logb
    push_cast
    field_simp
  rw [he, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (by positivity),
    Real.rpow_natCast]

theorem eventually_class_defect_envelope (s : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ ε D : ℕ, D ∈ Finset.Icc 1 N →
      classDefectKernel s N ε D ≤
        (2 : ℝ) ^ (-13 * (N : ℝ) * D / 60 +
          classLogarithmicConstant s * D * Real.log ((N : ℝ) + 2)) := by
  obtain ⟨n0, hn0⟩ := exists_nat_gt (eulerProduct⁻¹ ^ 2)
  filter_upwards [eventually_ge_atTop n0] with N hN
  intro ε D hD
  have hD1 := (Finset.mem_Icc.mp hD).1
  have hDN := (Finset.mem_Icc.mp hD).2
  have hN' : (n0 : ℝ) ≤ N := by exact_mod_cast hN
  have hphi : eulerProduct⁻¹ ^ 2 ≤ (N : ℝ) + 2 := by linarith
  apply (classDefectKernel_le s N ε D hD1 hDN).trans
  calc
    _ ≤ ((N : ℝ) + 2) ^ (31 * D) * (2 : ℝ) ^ (-13 * (N : ℝ) * D / 60) *
        (((N : ℝ) + 2) ^ ((3 * s + s ^ 2) * D) * ((N : ℝ) + 2) ^ (6 * D)) :=
      mul_le_mul (MarkerNormalizedRow.polynomial_prefactor_le N D hD1 hDN hphi)
        (mul_le_mul_of_nonneg_right (MarkerKernel.weight_factor_le s N D hD1 hDN)
          (by positivity)) (by positivity) (by positivity)
    _ = ((N : ℝ) + 2) ^ ((37 + 3 * s + s ^ 2) * D) *
        (2 : ℝ) ^ (-13 * (N : ℝ) * D / 60) := by
      ring
    _ = _ := by
      rw [polynomial_as_log_power, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring

def classPositiveDefectRow (s N ε : ℕ) : ℝ :=
  ∑ D ∈ Finset.Icc 1 N, classDefectKernel s N ε D

theorem eventually_classPositiveDefectRow_le (s ε : ℕ) :
    ∀ᶠ N : ℕ in atTop, classPositiveDefectRow s N ε ≤ (2 : ℝ) ^ (-(N : ℝ) / 10) := by
  apply MarkerDefectSum.eventually_defect_sum_le (classLogarithmicConstant s)
    (classLogarithmicConstant_nonneg s) (fun N D => classDefectKernel s N ε D)
  filter_upwards [eventually_class_defect_envelope s] with N hN
  intro D hD
  exact hN ε D hD

/-- Sum of the class kernels having the given target degree. -/
def kernel (s N ε m : ℕ) : ℝ :=
  ∑ D ∈ Finset.Icc 1 N, ∑ P : DefectFibre N ε D,
    if 2 * P.val.M = m then classProfileKernel s P.val else 0

theorem kernel_nonneg (s N ε m : ℕ) : 0 ≤ kernel s N ε m := by
  unfold kernel
  apply Finset.sum_nonneg
  intro D _
  apply Finset.sum_nonneg
  intro P _
  split_ifs
  · exact classProfileKernel_nonneg s P.val
  · exact le_rfl

theorem weighted_sum_eq (s N ε : ℕ) (a : ℕ → ℝ) :
    (∑ m ∈ Finset.range (2 * N + ε), kernel s N ε m * a m) =
      ∑ D ∈ Finset.Icc 1 N, ∑ P : DefectFibre N ε D,
        classProfileKernel s P.val * a (2 * P.val.M) := by
  unfold kernel
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro D hD
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro P _
  have hP : 2 * P.val.M ∈ Finset.range (2 * N + ε) :=
    Finset.mem_range.mpr (MarkerForwardRow.target_lt_source P (Finset.mem_Icc.mp hD).1)
  simp only [ite_mul, zero_mul]
  simp [hP]

theorem row_sum_eq (s N ε : ℕ) :
    (∑ m ∈ Finset.range (2 * N + ε), kernel s N ε m) = classPositiveDefectRow s N ε := by
  simpa only [mul_one, classPositiveDefectRow, classDefectKernel] using
    weighted_sum_eq s N ε (fun _ => 1)

theorem eventually_both_parities (s : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ ε : ℕ, ε ≤ 1 →
      (∑ m ∈ Finset.range (2 * N + ε), kernel s N ε m) ≤ (2 : ℝ) ^ (-(N : ℝ) / 10) := by
  filter_upwards [eventually_classPositiveDefectRow_le s 0,
    eventually_classPositiveDefectRow_le s 1] with N hzero hone
  intro ε hε
  rw [row_sum_eq]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hε with h | h
  · simpa only [h] using hzero
  · simpa only [h] using hone

/-! ### The family -/

section Family

open RepeatedMarkerNormalizedProfile RepeatedMarkerPositiveParameters

variable {α : Type} [Fintype α] (Ω : α → Type)
    [∀ a, Fintype (Ω a)] [∀ a, Nonempty (Ω a)]
    (U : ∀ a, Subgroup (Equiv.Perm (Ω a)))

theorem allocationSum_zero_of_ne (g : ℕ) (hg : g ≠ 0) :
    RepeatedMarkerPresentationSum.allocationSum (ι := Fin g) 0 = 0 := by
  rw [RepeatedMarkerPresentationSum.allocationSum_fin_eq,
    RepeatedMarkerProfileSmall.markerProfileSum_fin_zero_of_ne g hg, mul_zero]

/-- One admissible width of one support, divided by the class benchmark. -/
theorem support_term_eq (N ε r g f : ℕ) (hε : ε ≤ 1)
    (hn : RepeatedMarkerAggregateProfile.totalDegree r g f = 2 * N + ε)
    (q : AdmissibleWidth g) (s : ℕ) :
    ((3 : ℝ) ^ g) ^ s * ((RepeatedMarkerPresentationSum.allocationSum (ι := Fin g) q.1.1 : ℝ) *
        ((2 : ℝ) ^ q.1.1 * ((r + q.1.1).descFactorial q.1.1 : ℝ) *
          classMoment s (RepeatedMarkerAggregateProfile.targetDegree r q.1.1))) /
        classBenchmark s (2 * N + ε) =
      classProfileKernel s (parameter N ε r g f hε hn q) * classMomentRatio s (2 * (r + q.1.1)) := by
  have hB1 := classBenchmark_pos s (2 * (r + q.1.1))
  have hB2 := classBenchmark_pos s (2 * N + ε)
  have hratio := classBenchmark_ratio s N ε (r + q.1.1) hε
  change _ = ((3 : ℝ) ^ (s * g) *
      ((((classCriticalCoefficient s (r + q.1.1) : ℝ) / (classParityCoefficient s ε N : ℝ)) *
        ((weightedGaussianSum s (r + q.1.1) : ℝ) / (weightedGaussianSum s N : ℝ))) *
        ((2 : ℝ) ^ q.1.1 * (RepeatedMarkerPresentationSum.allocationSum (ι := Fin g) q.1.1 : ℝ)) *
        ((r + q.1.1).descFactorial q.1.1 : ℝ))) *
      (classMoment s (2 * (r + q.1.1)) / classBenchmark s (2 * (r + q.1.1)))
  rw [← hratio]
  unfold RepeatedMarkerAggregateProfile.targetDegree
  rw [← pow_mul, mul_comm g s]
  field_simp
  try ring

/-- One support, divided by the class benchmark: the class kernels of its admissible widths
against the class moment ratios. -/
theorem support_classSum_div_eq (N ε r g f : ℕ) (hε : ε ≤ 1)
    (hn : RepeatedMarkerAggregateProfile.totalDegree r g f = 2 * N + ε) (s : ℕ) :
    (((3 : ℝ) ^ g) ^ s * ∑ q : Width g,
        (RepeatedMarkerPresentationSum.allocationSum (ι := Fin g) q.1 : ℝ) *
          ((2 : ℝ) ^ q.1 * ((r + q.1).descFactorial q.1 : ℝ) *
            classMoment s (RepeatedMarkerAggregateProfile.targetDegree r q.1))) /
        classBenchmark s (2 * N + ε) =
      ∑ q : AdmissibleWidth g,
        classProfileKernel s (parameter N ε r g f hε hn q) * classMomentRatio s (2 * (r + q.1.1)) := by
  rw [Finset.mul_sum, Finset.sum_div]
  let w : Width g → ℝ := fun q =>
    ((3 : ℝ) ^ g) ^ s * ((RepeatedMarkerPresentationSum.allocationSum (ι := Fin g) q.1 : ℝ) *
      ((2 : ℝ) ^ q.1 * ((r + q.1).descFactorial q.1 : ℝ) *
        classMoment s (RepeatedMarkerAggregateProfile.targetDegree r q.1))) /
      classBenchmark s (2 * N + ε)
  have hbad : (∑ q : {q : Width g // ¬ (g = 0 ∨ 1 ≤ q.1)}, w q.1) = 0 := by
    apply Finset.sum_eq_zero
    intro q _
    have hg : g ≠ 0 := fun hg => q.2 (Or.inl hg)
    have hz : q.1.1 = 0 := by
      have h := q.2
      omega
    dsimp only [w]
    rw [hz, allocationSum_zero_of_ne g hg]
    simp
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun q : Width g => g = 0 ∨ 1 ≤ q.1) w
  rw [hbad, add_zero] at hsplit
  change (∑ q : Width g, w q) = _
  rw [← hsplit]
  exact Finset.sum_congr rfl fun q _ => support_term_eq N ε r g f hε hn q s

/-- The class form of `MarkerOrderRecurrence.positive_orderSum_div_benchmark_le`. -/
theorem positiveClassFamily_div_benchmark_le (N ε : ℕ) (hε : ε ≤ 1)
    (P : Subgroup (Equiv.Perm (Fin (2 * N + ε))) → Prop)
    (hU : ∀ a, IsPGroup 2 (U a))
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (hdegree : ∀ a, Fintype.card (Ω a) ≠ 2) (s : ℕ) :
    familyClassSum s (MarkerClass.positiveClassFamily Ω U N ε P) /
        classBenchmark s (2 * N + ε) ≤
      ∑ D ∈ Finset.Icc 1 N, ∑ p : DefectFibre N ε D,
        classProfileKernel s p.1 * classMomentRatio s (2 * p.1.M) := by
  have hc := MarkerClass.positiveClassFamily_le Ω U N ε P hU htrans hsep hdegree s
  apply (div_le_div_of_nonneg_right hc (classBenchmark_pos _ _).le).trans
  rw [Finset.sum_div]
  calc
    _ = ∑ σ : Support N ε, ∑ q : AdmissibleWidth σ.g,
        classProfileKernel s (parameter N ε σ.r σ.g σ.f hε σ.balance q) *
          classMomentRatio s (2 * (σ.r + q.1.1)) := by
      apply Finset.sum_congr rfl
      intro σ _
      exact support_classSum_div_eq N ε σ.r σ.g σ.f hε σ.balance s
    _ = ∑ z : Occurrence N ε,
        classProfileKernel s (parameterOfOccurrence N ε hε z) *
          classMomentRatio s (2 * (parameterOfOccurrence N ε hε z).M) := by
      rw [Fintype.sum_sigma]
      rfl
    _ ≤ _ := sum_occurrences_le N ε hε
      (fun p => classProfileKernel s p * classMomentRatio s (2 * p.M))
      (fun p => mul_nonneg (classProfileKernel_nonneg s p) (classMomentRatio_nonneg s _))

/-- The class form of `MarkerOrderRecurrence.orderSum_div_benchmark_le_row`: the positive-defect
marker family in the class recurrence. -/
theorem positiveClassFamily_div_benchmark_le_row (N ε : ℕ) (hε : ε ≤ 1)
    (P : Subgroup (Equiv.Perm (Fin (2 * N + ε))) → Prop)
    (hU : ∀ a, IsPGroup 2 (U a))
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (hdegree : ∀ a, Fintype.card (Ω a) ≠ 2) (s : ℕ) :
    familyClassSum s (MarkerClass.positiveClassFamily Ω U N ε P) /
        classBenchmark s (2 * N + ε) ≤
      ∑ m ∈ Finset.range (2 * N + ε), kernel s N ε m * classMomentRatio s m := by
  rw [weighted_sum_eq]
  exact positiveClassFamily_div_benchmark_le Ω U N ε hε P hU htrans hsep hdegree s

/-- With bounded smaller class ratios, the marker family is exponentially small. -/
theorem eventually_positiveClassFamily_div_benchmark_le (s : ℕ)
    (hU : ∀ a, IsPGroup 2 (U a))
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (hdegree : ∀ a, Fintype.card (Ω a) ≠ 2) :
    ∀ᶠ N : ℕ in atTop, ∀ ε : ℕ, ε ≤ 1 →
      ∀ P : Subgroup (Equiv.Perm (Fin (2 * N + ε))) → Prop,
      ∀ A : ℝ, 0 ≤ A → (∀ m < 2 * N + ε, classMomentRatio s m ≤ A) →
      familyClassSum s (MarkerClass.positiveClassFamily Ω U N ε P) /
          classBenchmark s (2 * N + ε) ≤ A * (2 : ℝ) ^ (-(N : ℝ) / 10) := by
  filter_upwards [eventually_both_parities s] with N hN
  intro ε hε P A hA htargets
  apply (positiveClassFamily_div_benchmark_le_row Ω U N ε hε P hU htrans hsep hdegree s).trans
  calc
    _ ≤ ∑ m ∈ Finset.range (2 * N + ε), kernel s N ε m * A := by
      apply Finset.sum_le_sum
      intro m hm
      exact mul_le_mul_of_nonneg_left (htargets m (Finset.mem_range.mp hm))
        (kernel_nonneg s N ε m)
    _ = A * ∑ m ∈ Finset.range (2 * N + ε), kernel s N ε m := by
      rw [← Finset.sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hN ε hε) hA

end Family

end SymmetricSubgroupAsymptotics.MarkerClassKernel

end
