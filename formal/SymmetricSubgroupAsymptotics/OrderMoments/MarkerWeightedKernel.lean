module

public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedBenchmark
public import SymmetricSubgroupAsymptotics.Markers.MarkerForwardRow

@[expose] public section

/-!
# The order-weighted marker kernel and its row

The weighted marker kernel replaces the critical coefficient, parity coefficient, and
Gaussian sum by their weighted forms, and carries the factor `3^{sg}` of the marker sign
contraction. It is at most `3^{sg} 2^{s²/4}` times the bound of the unweighted kernel
(`weightedProfileKernel_le`). Since `g ≤ 2D + 1`, this is a polynomial factor `(N+2)^{O(D)}`
per defect, so the row still decays like `2^{-N/10}` (`eventually_both_parities`), with the
logarithmic constant `31/log 2` raised to `(31 + 3s + s²)/log 2`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical
attribute [local instance] Fintype.ofFinite

namespace SymmetricSubgroupAsymptotics.OrderMoments.MarkerKernel

open MarkerGeometry RepeatedMarkerAllocationWeights RepeatedMarkerProfileBound

local instance defectFibreFinite (N ε D : ℕ) : Finite (DefectFibre N ε D) :=
  Finite.of_injective profileCode profileCode_injective

/-- The bound of `MarkerNormalizedKernel.profileKernel_le`, for any coefficient ratio `c`
and Gaussian ratio `G` satisfying its two inputs, the second up to a factor `A`. -/
theorem kernel_shape_le {N ε : ℕ} (P : Parameters N ε) (A c G : ℝ) (hA : 0 ≤ A)
    (hc0 : 0 ≤ c) (hG0 : 0 ≤ G)
    (hc : c ≤ (2 * (N : ℝ)) ^ (P.defect + P.repeats))
    (hG : G ≤ A * (eulerProduct⁻¹ ^ 2 * (P.M + 1) *
      (2 : ℝ) ^ (-(N : ℝ) * ((P.defect : ℝ) + P.repeats) / 2 +
        ((P.defect : ℝ) + P.repeats) ^ 2 / 4 + 1 / 4))) :
    c * G * (MarkerNormalizedKernel.markerWeight P.g P.f P.q *
        (markerProfileSum (Q := Fin P.q) P.g : ℝ)) * (P.M.descFactorial P.q : ℝ) ≤
      A * (eulerProduct⁻¹ ^ 2 * (P.M + 1) * (2 * (N : ℝ)) ^ (P.defect + P.repeats) *
        (N : ℝ) ^ P.q * (2 : ℝ) ^ (-13 * (N : ℝ) * P.defect / 60 + 6 * P.repeats + P.g + 1 / 4)) := by
  have hreal : (N : ℝ) = (P.M : ℝ) + P.defect + P.repeats := by
    exact_mod_cast P.degree_balance
  have hH : MarkerNormalizedKernel.markerWeight P.g P.f P.q *
      (markerProfileSum (Q := Fin P.q) P.g : ℝ) ≤
      (2 : ℝ) ^ (Real.logb 2 3 * (P.repeats : ℝ) ^ 2 / 4 + 6 * P.repeats + P.g) := by
    apply le_trans ((mul_le_mul_of_nonneg_right
      (MarkerNormalizedKernel.markerWeight_le_one P.g P.f P.q P.q_le_g)
      (MarkerNormalizedKernel.profile_sum_nonneg P.g P.q)).trans_eq (one_mul _))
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
      apply mul_le_mul _ hH
        (mul_nonneg (MarkerNormalizedKernel.markerWeight_nonneg _ _ _)
          (MarkerNormalizedKernel.profile_sum_nonneg _ _)) (by positivity)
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

/-- The order-weighted marker kernel. -/
def weightedProfileKernel (s : ℕ) {N ε : ℕ} (P : Parameters N ε) : ℝ :=
  (3 : ℝ) ^ (s * P.g) *
    ((((weightedCriticalCoefficient s P.M : ℝ) / (weightedParityCoefficient s ε N : ℝ)) *
      ((weightedGaussianSum s P.M : ℝ) / (weightedGaussianSum s N : ℝ))) *
      (MarkerNormalizedKernel.markerWeight P.g P.f P.q *
        (markerProfileSum (Q := Fin P.q) P.g : ℝ)) *
      (P.M.descFactorial P.q : ℝ))

theorem weightedProfileKernel_nonneg (s : ℕ) {N ε : ℕ} (P : Parameters N ε) :
    0 ≤ weightedProfileKernel s P := by
  have hc : 0 ≤ (weightedCriticalCoefficient s P.M : ℝ) := by
    exact_mod_cast weightedCriticalCoefficient_nonneg s P.M
  have ha : 0 ≤ (weightedParityCoefficient s ε N : ℝ) := by
    exact_mod_cast (weightedParityCoefficient_pos s ε N).le
  have hg : 0 ≤ (weightedGaussianSum s P.M : ℝ) := by
    exact_mod_cast (weightedGaussianSum_pos s P.M).le
  have hG : 0 ≤ (weightedGaussianSum s N : ℝ) := by
    exact_mod_cast (weightedGaussianSum_pos s N).le
  have hw := MarkerNormalizedKernel.markerWeight_nonneg P.g P.f P.q
  have hH := MarkerNormalizedKernel.profile_sum_nonneg P.g P.q
  unfold weightedProfileKernel
  positivity

/-- The weighted kernel is at most `3^{sg} 2^{s²/4}` times the bound of
`MarkerNormalizedKernel.profileKernel_le`. -/
theorem weightedProfileKernel_le (s : ℕ) {N ε : ℕ} (P : Parameters N ε) :
    weightedProfileKernel s P ≤ (3 : ℝ) ^ (s * P.g) * ((2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) *
      (eulerProduct⁻¹ ^ 2 * (P.M + 1) * (2 * (N : ℝ)) ^ (P.defect + P.repeats) *
        (N : ℝ) ^ P.q *
        (2 : ℝ) ^ (-13 * (N : ℝ) * P.defect / 60 + 6 * P.repeats + P.g + 1 / 4))) := by
  have hdegree : P.M + (P.defect + P.repeats) = N := by
    have h := P.degree_balance
    omega
  have hreal : (N : ℝ) = (P.M : ℝ) + P.defect + P.repeats := by
    exact_mod_cast P.degree_balance
  have hc := OrderMoments.coefficient_ratio_le s ε P.M (P.defect + P.repeats)
  rw [hdegree] at hc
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
  unfold weightedProfileKernel
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply kernel_shape_le P _ _ _ (by positivity)
    (div_nonneg (by exact_mod_cast weightedCriticalCoefficient_nonneg s P.M)
      (by exact_mod_cast (weightedParityCoefficient_pos s ε N).le))
    (div_nonneg (by exact_mod_cast (weightedGaussianSum_pos s P.M).le)
      (by exact_mod_cast (weightedGaussianSum_pos s N).le))
    hc hG'

/-- The second half of `MarkerNormalizedKernel.profileKernel_le_defectEnvelope`. -/
theorem profileBound_le_defectEnvelope {N ε : ℕ} (P : Parameters N ε) (hD : 1 ≤ P.defect) :
    eulerProduct⁻¹ ^ 2 * (P.M + 1) * (2 * (N : ℝ)) ^ (P.defect + P.repeats) *
        (N : ℝ) ^ P.q *
        (2 : ℝ) ^ (-13 * (N : ℝ) * P.defect / 60 + 6 * P.repeats + P.g + 1 / 4) ≤
      MarkerNormalizedKernel.defectEnvelope N P.defect := by
  have hN : 1 ≤ N := hD.trans P.defect_le
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hM : (P.M : ℝ) ≤ N := by
    have h : P.M ≤ N := by have hb := P.degree_balance; omega
    exact_mod_cast h
  have hh : P.defect + P.repeats ≤ 3 * P.defect := by
    have h := P.repeats_le_two_defect
    omega
  have hq := P.selected_le_three_defect hD
  have hlin : 6 * P.repeats + P.g ≤ 15 * P.defect := by
    have hk := P.repeats_le_two_defect
    have hg := P.markers_le
    omega
  have hlin' : 6 * (P.repeats : ℝ) + P.g ≤ 15 * P.defect := by exact_mod_cast hlin
  unfold MarkerNormalizedKernel.defectEnvelope
  apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    (by positivity) (by positivity)
  apply mul_le_mul _ (pow_le_pow_right₀ hN' hq) (by positivity) (by positivity)
  apply mul_le_mul _ (pow_le_pow_right₀ (by linarith) hh) (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The weighted kernel summed over one defect fibre. -/
def weightedDefectKernel (s N ε D : ℕ) : ℝ :=
  ∑ P : DefectFibre N ε D, weightedProfileKernel s P.val

theorem weightedDefectKernel_le (s N ε D : ℕ) (hD : 1 ≤ D) :
    weightedDefectKernel s N ε D ≤
      ((2 * D + 2 : ℕ) : ℝ) ^ 2 * MarkerNormalizedKernel.defectEnvelope N D *
        ((3 : ℝ) ^ (s * (2 * D + 1)) * (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4)) := by
  unfold weightedDefectKernel
  calc
    _ ≤ ∑ _P : DefectFibre N ε D, MarkerNormalizedKernel.defectEnvelope N D *
        ((3 : ℝ) ^ (s * (2 * D + 1)) * (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4)) := by
      apply Finset.sum_le_sum
      intro P _
      have hPD : P.val.defect = D := P.property
      have hg := P.val.markers_le
      rw [hPD] at hg
      have h3 : (3 : ℝ) ^ (s * P.val.g) ≤ (3 : ℝ) ^ (s * (2 * D + 1)) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left s hg)
      have hE := profileBound_le_defectEnvelope P.val (by omega)
      apply (weightedProfileKernel_le s P.val).trans
      rw [hPD] at hE ⊢
      calc
        _ ≤ (3 : ℝ) ^ (s * (2 * D + 1)) * ((2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) *
            MarkerNormalizedKernel.defectEnvelope N D) :=
          mul_le_mul h3 (mul_le_mul_of_nonneg_left hE (by positivity)) (by positivity)
            (by positivity)
        _ = _ := by ring
    _ = (Nat.card (DefectFibre N ε D) : ℝ) * (MarkerNormalizedKernel.defectEnvelope N D *
        ((3 : ℝ) ^ (s * (2 * D + 1)) * (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4))) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ _ := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (MarkerNormalizedKernel.defectEnvelope_nonneg N D)
      exact_mod_cast card_defect_fibre_le N ε D

/-- The logarithmic constant of the weighted row. -/
def logarithmicConstant (s : ℕ) : ℝ := (31 + 3 * s + s ^ 2) / Real.log 2

theorem logarithmicConstant_nonneg (s : ℕ) : 0 ≤ logarithmicConstant s := by
  unfold logarithmicConstant
  exact div_nonneg (by positivity) (Real.log_pos (by norm_num)).le

theorem polynomial_as_log_power (s N D : ℕ) :
    ((N : ℝ) + 2) ^ ((31 + 3 * s + s ^ 2) * D) =
      (2 : ℝ) ^ (logarithmicConstant s * D * Real.log ((N : ℝ) + 2)) := by
  have he : logarithmicConstant s * D * Real.log ((N : ℝ) + 2) =
      Real.logb 2 ((N : ℝ) + 2) * (((31 + 3 * s + s ^ 2) * D : ℕ) : ℝ) := by
    unfold logarithmicConstant Real.logb
    push_cast
    field_simp
  rw [he, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (by positivity),
    Real.rpow_natCast]

theorem weight_factor_le (s N D : ℕ) (hD : 1 ≤ D) (hDN : D ≤ N) :
    (3 : ℝ) ^ (s * (2 * D + 1)) * (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) ≤
      ((N : ℝ) + 2) ^ ((3 * s + s ^ 2) * D) := by
  have hx : (3 : ℝ) ≤ (N : ℝ) + 2 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hD.trans hDN
    linarith
  have h3 : (3 : ℝ) ^ (s * (2 * D + 1)) ≤ ((N : ℝ) + 2) ^ (3 * s * D) := by
    calc
      _ ≤ (3 : ℝ) ^ (3 * s * D) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hx _
  have h2 : (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) ≤ ((N : ℝ) + 2) ^ (s ^ 2 * D) := by
    calc
      _ ≤ (2 : ℝ) ^ (((s ^ 2 * D : ℕ) : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
        push_cast
        nlinarith [sq_nonneg (s : ℝ)]
      _ = (2 : ℝ) ^ (s ^ 2 * D) := Real.rpow_natCast _ _
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) _
  calc
    _ ≤ ((N : ℝ) + 2) ^ (3 * s * D) * ((N : ℝ) + 2) ^ (s ^ 2 * D) :=
      mul_le_mul h3 h2 (by positivity) (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; ring

theorem eventually_weighted_defect_envelope (s : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ ε D : ℕ, D ∈ Finset.Icc 1 N →
      weightedDefectKernel s N ε D ≤
        (2 : ℝ) ^ (-13 * (N : ℝ) * D / 60 +
          logarithmicConstant s * D * Real.log ((N : ℝ) + 2)) := by
  obtain ⟨n0, hn0⟩ := exists_nat_gt (eulerProduct⁻¹ ^ 2)
  filter_upwards [eventually_ge_atTop n0] with N hN
  intro ε D hD
  have hD1 := (Finset.mem_Icc.mp hD).1
  have hDN := (Finset.mem_Icc.mp hD).2
  have hN' : (n0 : ℝ) ≤ N := by exact_mod_cast hN
  have hphi : eulerProduct⁻¹ ^ 2 ≤ (N : ℝ) + 2 := by linarith
  apply (weightedDefectKernel_le s N ε D hD1).trans
  calc
    _ ≤ ((N : ℝ) + 2) ^ (31 * D) * (2 : ℝ) ^ (-13 * (N : ℝ) * D / 60) *
        ((N : ℝ) + 2) ^ ((3 * s + s ^ 2) * D) :=
      mul_le_mul (MarkerNormalizedRow.polynomial_prefactor_le N D hD1 hDN hphi)
        (weight_factor_le s N D hD1 hDN) (by positivity) (by positivity)
    _ = ((N : ℝ) + 2) ^ ((31 + 3 * s + s ^ 2) * D) *
        (2 : ℝ) ^ (-13 * (N : ℝ) * D / 60) := by
      rw [mul_right_comm, ← pow_add]
      congr 2
      ring
    _ = _ := by
      rw [polynomial_as_log_power, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring

def weightedPositiveDefectRow (s N ε : ℕ) : ℝ :=
  ∑ D ∈ Finset.Icc 1 N, weightedDefectKernel s N ε D

theorem eventually_weightedPositiveDefectRow_le (s ε : ℕ) :
    ∀ᶠ N : ℕ in atTop, weightedPositiveDefectRow s N ε ≤ (2 : ℝ) ^ (-(N : ℝ) / 10) := by
  apply MarkerDefectSum.eventually_defect_sum_le (logarithmicConstant s)
    (logarithmicConstant_nonneg s) (fun N D => weightedDefectKernel s N ε D)
  filter_upwards [eventually_weighted_defect_envelope s] with N hN
  intro D hD
  exact hN ε D hD

/-- Sum of the weighted state kernels having the given target degree. -/
def kernel (s N ε m : ℕ) : ℝ :=
  ∑ D ∈ Finset.Icc 1 N, ∑ P : DefectFibre N ε D,
    if 2 * P.val.M = m then weightedProfileKernel s P.val else 0

theorem kernel_nonneg (s N ε m : ℕ) : 0 ≤ kernel s N ε m := by
  unfold kernel
  apply Finset.sum_nonneg
  intro D _
  apply Finset.sum_nonneg
  intro P _
  split_ifs
  · exact weightedProfileKernel_nonneg s P.val
  · exact le_rfl

theorem weighted_sum_eq (s N ε : ℕ) (a : ℕ → ℝ) :
    (∑ m ∈ Finset.range (2 * N + ε), kernel s N ε m * a m) =
      ∑ D ∈ Finset.Icc 1 N, ∑ P : DefectFibre N ε D,
        weightedProfileKernel s P.val * a (2 * P.val.M) := by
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
    (∑ m ∈ Finset.range (2 * N + ε), kernel s N ε m) = weightedPositiveDefectRow s N ε := by
  simpa only [mul_one, weightedPositiveDefectRow, weightedDefectKernel] using
    weighted_sum_eq s N ε (fun _ => 1)

theorem eventually_both_parities (s : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ ε : ℕ, ε ≤ 1 →
      (∑ m ∈ Finset.range (2 * N + ε), kernel s N ε m) ≤ (2 : ℝ) ^ (-(N : ℝ) / 10) := by
  filter_upwards [eventually_weightedPositiveDefectRow_le s 0,
    eventually_weightedPositiveDefectRow_le s 1] with N hzero hone
  intro ε hε
  rw [row_sum_eq]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hε with h | h
  · simpa only [h] using hzero
  · simpa only [h] using hone

end SymmetricSubgroupAsymptotics.OrderMoments.MarkerKernel

end
